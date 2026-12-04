# QROM Security Report

## 1. Executive summary

## 2. Introduction

This report is about the actual security of leanSPHINCS against quantum adversaries. The question we want to answer is practical: how should the parameters of leanSPHINCS be set so that signatures made today remain secure in the long term, against quantum computers that do not exist yet but may exist within the lifetime of the deployment?

We approach the question from two sides.

* **Reductions.** A security proof bounds the forging probability of any adversary within a given model in terms of its resources: the number of hash evaluations, how many of them run in parallel, the number of signatures it obtains. Such a bound is a guarantee, but only within its model (the quantum random-oracle model or the random-permutation model, §3.1) and only as tight as the proof. A loose proof forces parameters larger than necessary.

* **Best-known attacks.** The concrete attacks (Grover search on a hash target, search for a covering FORS instance, and so on) give the other side: an upper bound on the security, and a check on how much the reductions lose. Where a reduction and an attack meet, the bound is tight and the parameters are set by the attack. Where they do not, the gap is the price of the proof, and we have to decide whether to pay it in parameters or to accept a proof-free margin.

Both sides depend on how one counts. A quantum adversary's cost is not a single number: hash evaluations, sequential depth, and the number of parallel processors each cost differently, and the wall-clock time of a sequential computation is set by the clock speed of the quantum computer (§7). The model section fixes these conventions and what "bits of security" means in this setting. The later sections apply them to the leanSPHINCS variants in question, state what the reductions prove and the attacks achieve, and end with the concrete numbers.

## 3. Model

A security statement about leanSPHINCS needs three things fixed: what the adversary is, what it is allowed to do with the hash function, and what it costs. This section fixes them.

**The adversary** is a quantum algorithm playing the strong unforgeability game (SUF-CMA): it receives a public key, may request signatures on messages of its choice, and wins if it outputs a pair (message, signature) that verifies and that the signer never returned. Signing requests are classical, since the signer is an honest party with a classical interface; the number of requests per key is bounded by the scheme's lifetime (the `signatureLimit`). The multi-user variant hands the adversary `num_users` public keys and lets it win under any one of them.

**The hash function** is the only cryptographic primitive leanSPHINCS uses. Every component (the WOTS chains, the Merkle trees, FORS, the message digest, the pseudorandom generation of secrets) is Keccak-256 applied to short tweaked inputs. There is no reduction from leanSPHINCS to a standard, well-studied assumption that is tight enough to set parameters by. So, like every security analysis of a SPHINCS-type scheme, we idealize the hash: we replace a part of it by a uniformly random object that the adversary can only access through queries, and we count those queries. Which part is replaced is the choice between the two models of §3.1. In both, a quantum adversary queries the ideal object *in superposition*, since a quantum computer running Keccak on a superposition of inputs does exactly that; this is what makes the models quantum (the "Q" in QROM and QRPM).

**The cost** of the adversary is measured in queries to the ideal object and in how they are arranged: the total number of queries (`queries_rom` in the QROM, where a query is one hash evaluation; `queries_perm` in the QRPM, where it is one permutation call), the number `depth` of sequential rounds they are made in (the query depth), the width of a round (the number `P` of parallel processors, with `queries ≤ P · depth`), and the number `num_sigs` of signing requests. Section 3.2 relates these to the gate counts and depth of a quantum circuit, and §3.3 turns a bound on the forging probability as a function of `(queries, depth, num_sigs)` into a number of bits.

Both models are idealizations, and a result in either one says nothing about attacks that exploit the real Keccak-256 beyond what the model exposes. We return to this in §6: no such attack is known, and the generic attacks are the best known.

### 3.1 QROM vs. QRPM

Keccak-256 is a sponge: the input, padded, is absorbed in blocks of 1088 bits into a 1600-bit state through the permutation Keccak-f[1600], and the first 256 bits of the state are the output. The 512 bits of the state that the input never touches directly are the capacity. The two models idealize this construction at two different levels.

**The quantum random-oracle model (QROM)** replaces the whole hash function by a uniformly random function `H`. The adversary's only access to `H` is through a query oracle that it may call on superpositions of inputs. The sponge structure is invisible: a query to `H` is one unit of cost regardless of the input length, and nothing can be learned about the inner state. This is the model of the SPHINCS+ security analysis and of the NIST submission, and the model in which the literature's bounds for hash-based signatures are stated. Its appeal is that the proofs are clean: every hash call of the scheme is one random cell.

**The quantum random-permutation model (QRPM)** idealizes one level lower. It replaces the permutation Keccak-f[1600] by a uniformly random permutation `φ` of the 1600-bit state and gives the adversary query access to both `φ` and its inverse `φ⁻¹`, again on superpositions. The hash function is then the real sponge construction evaluated over `φ`: a hash of a message of `m` bytes costs `⌊m / 136⌋ + 1` permutation calls, and the adversary may also call `φ` on states that no honest hash computation ever reaches, or run it backwards. This is the assumption Keccak was designed to meet. The designers' security claim for Keccak is a flat sponge claim in exactly this model, and it is the model in which the sponge construction's own security (collision and preimage resistance, indifferentiability from a random oracle) is proved. In leanVM's formalization the classical version is the model of the statement (`Statement/RandomPermutation.lean`: `π` and `π⁻¹`, lazily sampled, queried classically), and the quantum version with parallel rounds is the model of the proofs this report relies on (`Game.lean`, `Quantum.Model`).

**Which is the right one?** The QRPM is the weaker assumption and therefore the stronger result: everything the QRPM adversary can do, the QROM adversary can do, but not conversely. The two are connected by indifferentiability. Classically, the sponge over a random permutation is indifferentiable from a random oracle up to about `queries_perm² / 2^c` with `c = 512` the capacity (Bertoni, Daemen, Peeters, Van Assche 2008), a loss that is negligible at every query count we consider; so a classical random-oracle bound transfers to the classical random-permutation model essentially for free. Quantumly the picture is less settled. The quantum indifferentiability of the sponge is the subject of recent work (Alagic, Carolan, Majenz, Tokat 2025); leanVM's formalization found a gap in one of its lemmas, and that route is paused. This is why the reductions of §5 are proved *directly* in the QRPM, without passing through the QROM, and why the two models give different bounds in practice:

* In the QROM, the two Keccak calls that make up leanSPHINCS's message digest `H_msg` are one random cell, so the FORS-coverage event (the one that dominates the attacks) is bounded at its true price.
* In the direct QRPM proof, the two calls are two unrelated cells of the permutation, and the proof pays a union bound over the `2^16` index bits held by the second call. This is the `2^16` factor that separates the proved QRPM constant (`1566`) from the QROM one (`5.86`) in the depth term, about `16` bits of forging probability, or `8` bits of `queries`. It is a cost of the proof technique (leanVM's design notes call its removal "route B"), not of the model: no attack exploits it.
* The QRPM bound also carries terms specific to the sponge (the recorded-jump and capacity terms, `642 √queries_perm` and `queries_perm^{7/4}` in the closed form). These bound the adversary's ability to exploit the inner state, which the QROM assumes away. At Keccak's capacity of `512` bits every known attack of that kind (an inner collision at `2^{c/3}`, a capacity preimage at `2^{c/2}` quantum) is far above the `128`-bit targets of the scheme, so these terms too are proof artefacts at the parameters in question.

**The units differ.** `queries_rom` and `depth` in the QROM count hash evaluations and rounds of hash evaluations; `queries_perm` and `depth` in the QRPM count permutation calls and rounds of permutation calls. One hash of `m` bytes is `⌊m / 136⌋ + 1` permutation calls *in sequence* (the sponge absorbs block after block), so an adversary described at the hash level with `(queries_rom, depth)` is, at the permutation level, an adversary with `queries_perm` equal to the total block count of its hashes and a depth up to `⌊m / 136⌋ + 1` times larger. The permutation count is the real cost: that is what a quantum circuit for Keccak evaluates, so a bound or an attack stated in hash evaluations must be converted before it is compared with one stated in permutation calls, and the conversion is in the QRPM's favour. A bound of the shape `(a · √(queries · depth))²` stated at the hash level is a bound of `(a / b · √(queries_perm · depth))²` at the permutation level for `b`-block hashes, so a `b`-block hash reduces the apparent gap between the two models by `b²` in forging probability. For leanSPHINCS the block counts are: the chain steps, tree nodes, FORS leaves and nodes, the key derivations and the two message-digest calls (`R ‖ PK.seed ‖ PK.root ‖ M ‖ i`, 84 bytes) are one block each; the only multi-block calls are the two compressions, the WOTS public key (64 chain ends, 1072 bytes, 8 blocks) and the FORS root (24 roots, 432 bytes, 4 blocks). The `2^16` loss sits on the message digest, which is single-block, so the conversion does not reduce it; it would reduce by `6` bits the gap on an attack whose cost is dominated by the WOTS compression, and by `4` bits one dominated by the FORS compression.

So the choice of model does not change what is believed about the security of leanSPHINCS; it changes what is proved. The QRPM result is the one that assumes least, and its loss relative to the QROM result is quantified and attributable to identifiable proof steps. This report states both, uses the QRPM bound as the proved guarantee, and uses the QROM bound together with the attacks of §6 as the estimate of the actual security.

### 3.2 Cost model

### 3.3 Bit security in the quantum setting

## 4. SPHINCS variants

## 5. Security via reductions

## 6. Security via best-known attacks

## 7. Speed of quantum computers

## 8. Concrete numbers
