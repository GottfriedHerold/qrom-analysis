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

leanSPHINCS is SPHINCS+ (SLH-DSA) reduced to one fixed instance: Keccak-256 as the only hash, 128-bit digests, WOTS+C one-time signatures with a target-sum encoding instead of a checksum, a three-layer hypertree, and FORS as the few-time signature at the leaves. This section fixes the base parameters, names the knobs that matter for the quantum analysis, and lists the variants that the later sections cover.

**The base scheme** (leanVM's `Statement/LeanSphincs.lean`, the parameters of `Param/LeanParams.lean`):

| parameter | value |
|---|---|
| hash | Keccak-256, outputs truncated to `n = 128` bits |
| one-time signature | WOTS+C, 64 chains of 2-bit digits, target sum 128, 32-bit counter, at most `2^32` encoding attempts |
| hypertree | 3 layers of heights 8 + 8 + 10, so `h = 26` index bits and `2^26` FORS instances |
| few-time signature | FORS with `k = 24` trees of height `a = 10` |
| message digest | `H_msg(R, PK.seed, PK.root, M)`: two Keccak calls, 34 bytes read (30 FORS bytes, then the index) |
| lifetime | at most `N = 1,182,000,000 ≈ 2^30.14` signatures per key |

**The knobs.** Four parameters decide the quantum security; the rest (chain count, counter, attempts) only move the signer's work and the floor of the bound.

1. **The lifetime `N`** (the bound on `num_sigs`). It enters the security in exactly one place of consequence: the FORS *coverage rate* `ρ(N)`, the expected fraction of message digests whose FORS instance has already revealed every leaf the digest selects, after `N` signatures under one key. With `m ~ Bin(N, 2^-h)` the load of an instance, `ρ(N)` is the mean of `(1 - (1 - 2^-a)^m)^k`. A covered digest can be signed without any secret, so finding one is the cheapest forgery, and `ρ` multiplies both the attack's success and the bound's leading term. `ρ(N)` is a cliff: it is negligible up to `2^29` signatures and exceeds `1` at the proved lifetime (§8 has the curve). sphincs.art's rule sets each variant's lifetime as the largest `N` with `ρ ≤ 2`, so every variant sits at the top of its own cliff.
2. **The FORS shape `k × a` and the index bits `h`** set the cliff's position: more instances (`h`), more trees (`k`) or taller trees (`a`) move it to longer lifetimes, at the cost of signature size. They do not change the hash-target terms.
3. **The digest layout.** FIPS 205's Algorithm 19 reads the FORS leaves, the tree index and the leaf index from the digest in that order, 32 bytes per Keccak call. If `k · a + h ≤ 256` the digest is one call; leanSPHINCS's `240 + 26` bits need two, and the second call holds `16` bits of the index. This is invisible to the QROM, which sees one random cell either way, and costs the direct QRPM proof its `2^16` union bound (§3.1): a one-call digest is the scheme-side way to remove that loss. Which bits land in the second call depends on the layered-or-one-tree layout, through `h` and the height of the bottom layer.
4. **The hash length `n`.** Every hash-target term of the bound (and every Grover attack on a hash target) scales as `2^-n/2`; the coverage term does not scale with `n` at all, only with `N`. So a longer hash buys security only where the coverage term is not already dominant, that is, below the cliff.

**The variants.** sphincs.art (`leanSPHINCS.tex`) proposes a family indexed by the lifetime, `2^24` to `2^32`, in two layouts: three layers with the FORS shape adjusted, and a single tree of height `h` whose keys may be *pruned* to a kept subtree (a shorter lifetime for a smaller key). The table lists each variant with the quantities the later sections use: the index bits, the digest's byte count and call count, the index bits held by the second call (the `2^lo` loss of the direct QRPM proof), the coverage rate at the variant's proved lifetime, and the resulting depth coefficients of the two bounds (§5). All of it is computed from the closed forms, calibrated at leanSPHINCS's certified rate; only the first and the last rows are proved.

| variant | `h` | digest bytes / calls | `lo` | `ρ` at `N` | QRPM coefficient | QROM coefficient |
|---|---|---|---|---|---|---|
| leanSPHINCS, `2^30`, layered 8+8+10, FORS 24×10 (proved) | 26 | 34 / 2 | 16 | 1.47 | 1566 | 5.85 |
| `2^24`, layered 7+7+10, FORS 19×9 | 24 | 26 / 1 | 0 | 0.55 | 48 | 5.05 |
| `2^26`, layered 7+7+10, FORS 23×9 | 24 | 30 / 1 | 0 | 0.43 | 47 | 4.92 |
| `2^28`, layered 7+7+10, FORS 24×10 | 24 | 34 / 2 | 15 | 1.27 | 1044 | 5.69 |
| `2^32`, layered 9+9+10, FORS 24×10 | 28 | 35 / 2 | 17 | 1.48 | 2204 | 5.86 |
| `2^24`, one tree `h = 20`, FORS 24×10 | 20 | 33 / 2 | 8 | 0.64 | 107 | 5.14 |
| `2^28`, one tree `h = 24`, FORS 24×10 | 24 | 33 / 2 | 8 | 1.27 | 132 | 5.69 |
| `2^30`, one tree `h = 26`, FORS 24×10 | 26 | 34 / 2 | 16 | 1.43 | 1544 | 5.82 |
| leanSPHINCS at lifetime `2^29` (proved, branch `lifetime-2pow29`) | 26 | 34 / 2 | 16 | `4.6 · 10^-6` | 47 | 4.45 |

Two things stand out. The `2^24` and `2^26` layered variants have one-call digests (`171 + 24` and `207 + 24` bits), which brings the QRPM coefficient from four digits down to `47`, the same as the QROM's up to the hybrid's constant; the one-tree variants with `h ≤ 24` keep only the leaf byte in the second call (`lo = 8`). And because every variant is set at its cliff, the coverage rates are all between `0.4` and `1.5`: the variants differ in the proof's loss, not in the coverage attack, which sits at the same place for all of them. The last row is not a sphincs.art variant but leanSPHINCS with its lifetime halved, below the cliff: that single change removes the coverage term from the bound, and it is the second parameter set for which the full proof has been run.

**What is proved and what is extrapolated.** leanVM's proof is specific to one parameter set; the lifetime and the hash length are baked into it. Two points are proved: leanSPHINCS as specified (`N = 1,182,000,000`) and leanSPHINCS at `N = 2^29`. The rest of the table is the parameterized bound of `Param/Bound.lean`, a function of the parameters that agrees with the proved bound at the proved points, applied within the family `InFamily` (digests of 128 to 256 bits, the target-sum and counter conventions of leanSPHINCS, a one- or two-call digest with every FORS leaf in the first call, a lifetime at most leanSPHINCS's). For the variants it is a conjecture, stated precisely there, and the numbers in this report for them are to be read as such.

**What the report does not vary.** Replacing Keccak-256 by another hash changes the model, not just the numbers: a random permutation with a 512-bit capacity is specific to Keccak, and the sponge terms of the QRPM bound would have to be redone for a compression-function design. The encoding attempt limit `2^32` enters only the floor of the bound through the signer's worst-case work, and matters only below `2^50` queries.

## 5. Security via reductions

## 6. Security via best-known attacks

## 7. Speed of quantum computers

## 8. Concrete numbers
