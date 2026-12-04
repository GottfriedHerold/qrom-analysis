# SphincsQuantumSecurity

leanSPHINCS's security against quantum adversaries in the random-permutation model, as an end
statement with the shape of the bound in the number of permutation calls and the amount of
parallelism, **proved**: `SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity`
(`SphincsQuantumSecurity/Proof.lean`, plus the tightened `…Super` and `…64` of the same file), with
Lean's three axioms only (pinned by the
`#guard_msgs` checks of `SphincsQuantumSecurity.lean`, which fail the build otherwise).

The proof is leanVM PR 760's (leanVM commit `0042b0f7f71e14572104760ad9d580fe27589972`,
`github.com/leanEthereum/leanVM`), vendored verbatim: its `formal/quantum` project and the path
dependencies it requires (`formal/Statement`, `formal/common`, `formal/lean_xmss`). This repository
builds on its own; the sibling clone of PR 760 is not needed. Lean `v4.35.0`, Mathlib
`v4.35.0`, VCVio's quantum oracle programs, at PR 760's pins.

## The statement

**Model.** Keccak-f[1600] is a uniformly random permutation `φ` of the sponge state `X × Z`
(1088 rate bits, 512 capacity bits, XOR groups; `Quantum.Model`). The adversary calls `φ` and
`φ⁻¹` on superpositions, `|x, y⟩ ↦ |x, y ⊕ φ x⟩`. Key generation, the signer and the verifier are
the statement's classical algorithms, making classical basis calls of the same `φ`
(`Quantum.SufCma.permImpl`); their calls are not charged to the adversary.

**Parallelism** (`Quantum.SufCma.GamePar`). The adversary's calls come in rounds. A round of width
`w` applies `w` oracle unitaries at once on `w` disjoint query registers, each slot calling `φ` or
`φ⁻¹`; its semantics is the product unitary (`run₂_challenged_permRound`). Between rounds any
local quantum operation is allowed. The budgets are worst-case over all computation paths
(`SphincsQuantumSecurity/Game.lean`):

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
leanVM's `Sphincs.RandomPermutationModel.sufCmaScheme` in its quantum game
`Quantum.SufCma.winProbPar`.

**Bound** (`SphincsQuantumSecurity.ParallelQrpmSecure sh qMax`, `EndStatement.lean`). For every
adversary with `q ≤ qMax` calls in `d` rounds:

```
Pr[forge] ≤ ((a · √(q · min(d, q)) + b · q + c · √q + e) / 2^64)²
```

with `sh = (a, b, c, e)` a `BoundShape` (`Bound.lean`). In processors `P` and depth `D`
(`ParallelQrpmSecure.processors`, `q = P · D`):

```
Pr[forge] ≤ ((a · D · √P + b · P · D + c · √(P · D) + e) / 2^64)²
```

so a sequential adversary pays `a · q` (Grover's `q²/2^128` scaling) and `P` processors gain
only `√P`.

**The end statement** `LeanSphincsParallelQrpmSecurity` is `ParallelQrpmSecure` at the constants
`sphincsBoundShape`, for `q ≤ 2^88`:

```
Pr[forge] ≤ ((1566 · √(q · min(d, q)) + q / 2^25 + 641 · √q + 57 · 2^30) / 2^64)²
```

Of the `1566`: `4.9` is the `h`-round term, `1522` the FORS coverage event paid on half-cells
(the direct QRPM proof's `2^16` loss, absent in the QROM where the two `H_msg` calls regroup), and
`39` the hiding hybrid. Converting to bits of security is a separate step; at `q = 2^64`,
`d = 2^40` the bound is at most `1/6`.

## Tightened constants

Of PR 760's constants only the linear term `q / 2^25` is slack: it absorbs, at `q = 2^88`, the
sponge's recorded-jump term, which really grows like `q^{7/4}` (the amplitude is
`19.1 · √(q + 2.85 · 2^60) · S · S^{1/4} / 2^163` with `S = 6 q + 2^66`, an `(epsQ)^{1/2}` with
`epsQ ≤ 37 S³ / 2^512`). `Tight.lean` redoes PR 760's closed form with this term at its true
growth instead of at its value at `q = 2^88`, giving two further end statements (`EndStatement.lean`,
proved in `Proof.lean`, both pinned to the three axioms):

* `LeanSphincsParallelQrpmSecuritySuper`, `q ≤ 2^88` (`sphincsSuperShape`, a `SuperShape`):

  ```
  Pr[forge] ≤ ((1566 · √(q · min(d, q)) + 642 · √q + 231 · q^{7/4} / 2^99 + 57 · 2^30) / 2^64)²
  ```

* `LeanSphincsParallelQrpmSecurity64`, `q ≤ 2^64` (`sphincsBoundShape64`, no depth-independent
  term beyond `√q`):

  ```
  Pr[forge] ≤ ((1566 · √(q · min(d, q)) + 642 · √q + 57 · 2^30) / 2^64)²
  ```

The `q^{7/4}` term is below `q / 2^25` on the whole range (`231 < 256` at `q = 2^88`); the `√q`
coefficient grows from `641` to `642` to absorb a leftover `q / 2^115`. In bits
(`-log2` of the bound; the `2^64` column is the `q ≤ 2^64` statement):

| `q` | `d` | PR 760's shape | `q^{7/4}` shape | `q ≤ 2^64` |
|---|---|---|---|---|
| `2^64` | `1` | 41.6 | 41.8 | 41.8 |
| `2^64` | `2^10` | 32.7 | 32.7 | 32.7 |
| `2^72` | `1` | 31.9 | 33.8 | |
| `2^76` | `1` | 25.3 | 29.8 | |
| `2^80` | `1` | 17.8 | 25.2 | |
| `2^80` | `2^10` | 15.3 | 16.7 | |
| `2^84` | `1` | 10.0 | 15.9 | |
| `2^84` | `2^10` | 9.1 | 12.0 | |
| `2^88` | `1` | 2.0 | 2.3 | |

So the gain is for sequential-ish adversaries with many calls (up to 7 bits at `q = 2^80`,
`d = 1`); for `d ≥ 2^20` or `q ≤ 2^68` the depth term dominates and the shapes agree. The
remaining constants are not slack in the closed form: `1566` is `4.9 + 1522 + 39` with `1522` the
`√(24 · 2^16 · ρ)` of the FORS coverage event on half-cells (removing the `2^16` is the open
"route B" of PR 760's design notes), `641` is dominated by the encoding's `2 · 2^15 · 6 q / 2^128`,
and `57 · 2^30` is the floor's recorded trial mass (actual value `56.001 · 2^30`). Improving them
means changing PR 760's proof, not its closed form.

## Beyond the proved statement: hash length, variants, lifetime, multi-user, attacks

`ANALYSIS.md` works out what the bound depends on. In short: the hash-target terms scale as
`2^-n/2`, the FORS coverage term (`1522` of the `1566`) does not scale with the hash length but
with the lifetime (a cliff at `N ≈ 2^30`: negligible at `N ≤ 2^29`), and the `2^16` inside it
disappears for a scheme variant whose message digest is one Keccak call (sphincs.art's `2^24` and
`2^26` layered variants: depth coefficient `47` instead of `1566`). Multi-user security replaces
the coverage rate by the worst user's (PR 760's certified `ρ_max`) and adds `0.51 n²/2^128`; the
hash targets gain nothing from many users. The matching attacks are Grover on a hash target
(`√(q d')/2^64`) and Grover on FORS coverage (`√ρ √(q d')/2^64`); the floor, the `q^{7/4}` term
and the seed term have no attack.

In Lean (all pinned to the three axioms by the root file):

* `Qrom.lean`: the depth-aware QROM end statement (`LeanSphincsParallelQromSecurity`,
  `((5.86 √(q d') + q/2^55 + 257.3 √q + 1.818 · 2^32)/2^64)²`, every `q`) and the multi-user QROM
  end statement (`LeanSphincsMultiUserQromSecurity ρ n total`, with instances at `2^10` to `2^64`
  users), restating PR 760's `Quantum.Qrom.Sphincs` theorems;
* `Param/Scheme.lean`: leanSPHINCS over its parameters (`Params`: digest bytes, hence the hash
  length `n`, chains and target sum; counter and attempts; layer heights; FORS `k × a`; lifetime),
  `sufCmaScheme p`;
* `Param/LeanParams.lean`, `Param/Instance.lean`: `leanParams`, and the proofs that the generic
  verifier, key generation and signer at `leanParams` are the statement's (`verify_eq`,
  `keygenFromSeed_eq`, `sign_eq`, up to the repackaging of the record types);
* `Param/Bound.lean`: the coverage rate `coverageRate p` as a function of the parameters (with its
  certified value `≤ 1.4726` at `leanParams`), the digest layout's `loBits p`, the parameterized
  bound `paramEval p q d`, the statement `ParamQrpmSecure p qMax`, the proved instance
  `paramEval leanParams q d ≤ sphincsSuperShape.eval q d`, and the explicit `Conjecture` on the
  family `InFamily` (not proved: PR 760's proof is specific to `n = 128` and `N = 1,182,000,000`).

`analysis/variants.py` computes the tables of `ANALYSIS.md` (exact binomial coverage rates, the
sphincs.art variants' digest layouts, crossovers of bounds and attacks, multi-user and hash-length
tables).

**Proved at the lifetime `2^29`: the branch `lifetime-2pow29`** (worktree
`../SphincsQuantumSecurity-l29`). The branch rebuilds the vendored proof with
`Sphincs.signatureLimit = 2^29` (the one constant of `Statement/LeanSphincs.lean` changed, the
coverage certificate `coverCert` re-checked by the kernel at that lifetime: rate
`rhoCov = 4.61 · 10^-6` instead of `1.4726`) and redoes the closed form (`Lifetime.lean`):

* `LeanSphincsParallelQrpmSecurityL29Super`, `q ≤ 2^88`:
  `((47 √(q d') + 642 √q + 231 q^{7/4}/2^99 + 57 · 2^30) / 2^64)²`;
* `LeanSphincsParallelQrpmSecurityL29_64`, `q ≤ 2^64`: `((47 √(q d') + 642 √q + 57 · 2^30) / 2^64)²`;

`1566` becomes `47` (`4.899 + 2.7 + 39`): about `10` bits of forging probability wherever the
depth term dominates, `2^-1` at `2^57.9` instead of `2^52.9` sequential calls. The multi-user
certificate (`quantum/.../Multi/CovMaxTab.lean`) is regenerated at `2^29` by
`analysis/covmax_cert.py`: worst-user rates `0.0068` at `2^10` users, `0.0136` at `2^20`,
`0.0218` at `2^32`, `0.0354` at `2^40`, `0.149` at `2^48`, `0.600` at `2^56`, `2.135` at `2^64`
(against `2.31`, `10.95`, `116.4`, `483.3`, `1791`, `6059`, `17861`), and the closed multi-user
bounds improve accordingly (`2^-43`, `2^-63`, `2^-23` for the three cases of PR 760's
`Multi/BoundValue.lean`). The branch's root file pins its theorems the same way. `ANALYSIS.md`
§6 has the details; the floor `57 · 2^30` is not re-derived there.

## The proof

`Proof.lean` derives the statement from two theorems of the vendored `quantum` project:
`Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security` (the parallel quantum SUF-CMA theorem
with the bound `sphincsQrpmDepthBound q d`) and `sphincsQrpmDepthBound_le` (its closed form for
`q ≤ 2^88`), through the bridge `ParallelQrpmSecure.of_quantumStronglyUnforgeablePar`. The
closed form is `sphincsBoundShape.eval q d` up to `ring`. The two tightened statements use
`Tight.sphincsQrpmDepthBound_le_super` and `Tight.sphincsQrpmDepthBound_le_64` in its place, with
`q · √(q · √q) = q^{7/4}`. The structure `Theorems` lists the three statements;
`theorems : Theorems` is their proof.

The parallel model is the one of the note `parallel-qrom-security.pdf` (Eylon Yogev, private
communication): `P` parallel queries per step for `D` steps. There the oracle is a random
function; here it is Keccak-f as a random permutation with its inverse, and the depth-sensitive
term `√(q · min(d, q))` equals the note's `D · √P` at `q = P · D`.

## Layout

```
SphincsQuantumSecurity.lean   root; pins the theorems to Lean's three axioms
SphincsQuantumSecurity/       this project's own files
  Game.lean                   the adversary, winProb, the four budgets, callsAtMost_of_width
  Bound.lean                  BoundShape, eval, evalPD, eval_le_evalPD, sphincsBoundShape
  EndStatement.lean           ParallelQrpmSecure, processors, the bridge, Theorems
  Tight.lean                  PR 760's closed form with the sponge term at its true growth:
                              sphincsQrpmDepthBound_le_super (q ≤ 2^88), _le_64 (q ≤ 2^64)
  Proof.lean                  the proofs from the vendored theorems and Tight.lean
  Qrom.lean                   the QROM end statements: depth-aware single-user, multi-user
  Param/Scheme.lean           leanSPHINCS over its parameters (hash length, layout, FORS, lifetime)
  Param/LeanParams.lean       leanSPHINCS's parameters
  Param/Instance.lean         the generic scheme at leanParams is the statement's
  Param/Bound.lean            coverageRate, loBits, paramEval, ParamQrpmSecure, the Conjecture
ANALYSIS.md                   hash length, variants and lifetime, multi-user, attacks, what improved
analysis/variants.py          the numbers of ANALYSIS.md
analysis/covmax_cert.py       regenerates PR 760's multi-user coverage certificate at a lifetime
                              (on the branch lifetime-2pow29; main's certificate is PR 760's)
quantum/                      leanVM PR 760's formal/quantum, verbatim: the QRPM, the sponge
                              lemmas, the games, the leanXMSS and leanSPHINCS proofs, their
                              design notes (quantum/design/) and overview (quantum/README.md)
Statement/                    leanVM's formal/Statement, verbatim: the schemes' definitions
common/                       leanVM's formal/common, verbatim: the classical model's facts
lean_xmss/                    leanVM's formal/lean_xmss, verbatim: leanXMSS's classical proof
                              (quantum/ reuses its target-sum codeword lemmas)
```

The root `lakefile.toml` requires `quantum` by path, which requires `../Statement`, `../common`
and `../lean_xmss` as in leanVM; the git pins are leanVM's. The statement's own modules are
`Quantum.Model`, `Quantum.Par.Spec`, `Quantum.SufCma.Game`, `Quantum.SufCma.GamePar`,
`Quantum.Xmss.Keccak` (`keccakStateEquiv`) and `Statement.LeanSphincs`.

## Building

`lake build` at the root builds everything the statement and proof import. A cold build fetches
the git dependencies and compiles VCVio, PolyFun and CompPoly from source (Mathlib comes from its
cache, `lake exe cache get`), then the vendored projects: hours of CPU for the full `quantum`
chain. To start from an existing build of leanVM PR 760 (or of this repository), copy or hard-link
its `.lake/packages` to `.lake/packages` and each of `Statement/.lake`, `common/.lake`,
`lean_xmss/.lake`, `quantum/.lake` into place; Lake's traces are content-hashed, so an unchanged
module is not rebuilt.
