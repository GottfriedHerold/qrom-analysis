# SphincsQuantumSecurity

The end statement of leanSPHINCS's security against quantum adversaries in the random-permutation
model, with the shape of the bound in the number of permutation calls and the amount of
parallelism. A Lean 4 project (Lean `v4.35.0`, Mathlib `v4.35.0`, VCVio's quantum oracle
programs), started on 2026-12-04 for the QROM/QRPM analysis of the post-quantum Ethereum
signature schemes. The statement is stated, not proved, here: `SphincsQuantumSecurity.Theorems`
lists it as the one theorem to deliver.

## The statement

**Model.** Keccak-f[1600] is a uniformly random permutation `φ` of the sponge state `X × Z`
(1088 rate bits, 512 capacity bits, XOR groups). The adversary calls `φ` and `φ⁻¹` on
superpositions, `|x, y⟩ ↦ |x, y ⊕ φ x⟩`. Key generation, the signer and the verifier are the
statement's classical algorithms, making classical basis calls of the same `φ`
(`Quantum.SufCma.permImpl`); their calls are not charged to the adversary.

**Parallelism.** The adversary's calls come in rounds. A round of width `w` applies `w` oracle
unitaries at once on `w` disjoint query registers, each slot calling `φ` or `φ⁻¹`; its semantics
is the product unitary (`Quantum.SufCma.run₂_challenged_permRound`). Between rounds any local
quantum operation is allowed. The budgets are worst-case over all computation paths:

| Predicate | Meaning |
|---|---|
| `CallsAtMost A q` | the widths of all rounds add up to at most `q` (total calls, `φ` and `φ⁻¹`) |
| `DepthAtMost A d` | at most `d` rounds (query depth) |
| `WidthAtMost A P` | every round has width at most `P` (processors) |
| `SigningRequestsAtMost A s` | at most `s` classical signing requests |

`callsAtMost_of_width`: `P` processors for `d` rounds make at most `P · d` calls.

**Game.** Strong unforgeability under chosen-message attack: the adversary gets the public key,
asks signatures on messages of its choice (classical queries, answered by the deterministic
signer), and outputs `(m, σ)`. It wins if `σ` verifies for `m` and the signer never returned
`σ` for `m`, with at most `signatureLimit = 1,182,000,000` requests in the transcript. This is
leanVM's `Sphincs.RandomPermutationModel.sufCmaScheme` in leanVM's quantum game
`Quantum.SufCma.winProbPar`.

**Bound** (`SphincsQuantumSecurity.ParallelQrpmSecure sh qMax`). For every adversary with
`q ≤ qMax` calls in `d` rounds:

```
Pr[forge] ≤ ((a · √(q · min(d, q)) + b · q + c · √q + e) / 2^64)²
```

with `sh = (a, b, c, e)` a `BoundShape`. In processors `P` and depth `D`
(`ParallelQrpmSecure.processors`, `q = P · D`):

```
Pr[forge] ≤ ((a · D · √P + b · P · D + c · √(P · D) + e) / 2^64)²
```

so a sequential adversary pays `a · q` (Grover's `q²/2^128` scaling) and `P` processors gain
only `√P`.

**The end statement** `LeanSphincsParallelQrpmSecurity` is `ParallelQrpmSecure` at the constants
leanVM PR 760 proves (`sphincsBoundShape`, `q ≤ 2^88`):

```
Pr[forge] ≤ ((1566 · √(q · min(d, q)) + q / 2^25 + 641 · √q + 57 · 2^30) / 2^64)²
```

Of the `1566`: `4.9` is the `h`-round term, `1522` the FORS coverage event paid on half-cells
(the direct QRPM proof's `2^16` loss, absent in the QROM where the two `H_msg` calls regroup), and
`39` the hiding hybrid. Converting to bits of security is a separate step; at `q = 2^64`,
`d = 2^40` the bound is at most `1/6`.

## Relation to leanVM PR 760 and to the parallel-QROM note

* PR 760 (leanVM commit `0042b0f7`) proves `Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security`
  and the closed form `sphincsQrpmDepthBound_le`. Together they prove exactly
  `LeanSphincsParallelQrpmSecurity`: `checks/CheckAgainstPr760.lean` restates this project's
  definitions over PR 760's modules and derives the statement from those two theorems, with Lean's
  three axioms only. Run it from the PR's `formal/quantum` directory with
  `lake env lean <path>/checks/CheckAgainstPr760.lean`. The statement is kept separate here so
  that the constants and the shape can be improved independently of that proof.
* `ParallelQrpmSecure.of_quantumStronglyUnforgeablePar` is the bridge from PR 760's theorem
  shape (`QuantumStronglyUnforgeablePar`) to this statement, in Lean.
* The parallel model is the one of the note `parallel-qrom-security.pdf` (Eylon Yogev, private
  communication): `P` parallel queries per step for `D` steps. There the oracle is a random
  function; here it is Keccak-f as a random permutation with its inverse, and the depth-sensitive
  term `√(q · min(d, q))` equals the note's `D · √P` at `q = P · D`.

## Layout

```
Statement/                 leanVM's statement of leanSPHINCS, copied verbatim from PR 760
  Keccak.lean              Keccak-f[1600] on 25 lanes
  Fast/Keccak.lean         @[csimp] lemmas making the compiled Keccak fast
  RandomPermutation.lean   the classical random-permutation model (π, π⁻¹, QueryCostAtMost)
  SufCma.lean              the generic scheme and classical SUF-CMA game
  HashSignatures.lean      sizes, tweakable hash, chains and Merkle paths shared by both schemes
  LeanSphincs.lean         leanSPHINCS: parameters, keys, signer, verifier, sufCmaScheme
Quantum/                   the quantum model and games, copied from PR 760's formal/quantum
  Model.lean               the QRPM: φ uniform, forward and inverse oracle unitaries
  Par/Spec.lean            rounds of calls on disjoint registers, serialization
  SufCma/Game.lean         the sequential quantum SUF-CMA game (QuantumStronglyUnforgeable)
  SufCma/GamePar.lean      the parallel game (QuantumStronglyUnforgeablePar); one import changed
  PortPerm.lean            portPerm, extracted from Quantum/Classical.lean
  KeccakState.lean         keccakStateEquiv : KeccakState ≃ X × Z, extracted from Quantum/Xmss/Keccak.lean
SphincsQuantumSecurity/    this project's own files
  Game.lean                the adversary, winProb, the four budgets, callsAtMost_of_width
  Bound.lean               BoundShape, eval, evalPD, eval_le_evalPD, sphincsBoundShape
  EndStatement.lean        ParallelQrpmSecure, processors, the bridge, Theorems
SphincsQuantumSecurity.lean  root; pins the proved lemmas to Lean's three axioms
checks/CheckAgainstPr760.lean  the derivation from PR 760's theorems (run in PR 760's project)
```

Copied files are from leanVM commit `0042b0f7f71e14572104760ad9d580fe27589972`
(`github.com/leanEthereum/leanVM`, PR #760). `Quantum/SufCma/GamePar.lean` differs from the
original only in importing `Quantum.PortPerm` instead of `Quantum.Classical`.

## Building

`lake build` (the dependency pins are PR 760's). The dependencies were hard-linked from the
built PR 760 clone (`../leanVM-pr760-qrpm/formal/quantum/.lake/packages`) into `.lake/packages`;
on a fresh machine `lake build` fetches them and builds VCVio, PolyFun and CompPoly from source
(Mathlib comes from its cache with `lake exe cache get`). The root file's `#guard_msgs` checks
fail the build if a proved lemma acquires an axiom beyond `propext`, `Classical.choice`,
`Quot.sound`.
