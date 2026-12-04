module

public import SphincsQuantumSecurity.Bound
public import Quantum.Qrom.Sphincs.DepthSecurity

@[expose] public section

/-!
# leanSPHINCS in the QROM: parallel and multi-user end statements

The same end statements as `EndStatement.lean`, in the quantum random-oracle model (QROM):
Keccak-256 as one uniformly random function `H` on byte strings of at most 1088 bytes
(`Quantum.Qrom.Model`), called on superpositions; `q` counts calls of `H`. A stronger assumption
than the QRPM's (an ideal hash instead of an ideal permutation), under which PR 760's proofs
regroup the two `H_msg` calls of a message into one random-oracle cell, so that FORS coverage
costs its certified price `ρ · 2^-128` and the direct QRPM route's `2^16` half-cell loss is
absent. A QRPM adversary with `q` permutation calls computes at most `q` hashes.

* `ParallelQromSecure sh`: every parallel adversary (`q` calls of `H` in `d` rounds, at most
  `signatureLimit` signing requests) forges with probability at most `sh.eval q d`, for every `q`.
  `LeanSphincsParallelQromSecurity` at the constants of PR 760's `sphincsQromDepthBound_le`:
  `((5.86 √(q · min(d, q)) + q / 2^55 + 257.3 √q + 1.818 · 2^32) / 2^64)²`.
* The multi-user statements of `main` are not on this branch (its lifetime `2^29` has no
  regenerated multi-user coverage certificates).
-/

open scoped ENNReal
open IPFunctor

namespace SphincsQuantumSecurity.Qrom

open Quantum.Qrom.Sphincs (sphincsRom)

/-! ## Parallel adversaries -/

/-- A parallel QROM adversary against leanSPHINCS. -/
abbrev AdversaryPar :=
  Quantum.Qrom.SufCma.AdversaryPar Sphincs.PublicKey HashSig.Message (Option Sphincs.Signature)
    Sphincs.Forgery

/-- The winning probability of the parallel QROM game. -/
noncomputable def winProbPar (A : AdversaryPar) : ℝ≥0∞ :=
  Quantum.Qrom.SufCma.winProbPar sphincsRom A

/-- At most `q` calls of `H` on every path. -/
def HashCallsAtMost (A : AdversaryPar) (q : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk)
    (Quantum.Qrom.SufCma.cmdChargePar Quantum.Qrom.SufCma.widthCharge) q

/-- At most `d` rounds on every path. -/
def DepthAtMost (A : AdversaryPar) (d : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk)
    (Quantum.Qrom.SufCma.cmdChargePar Quantum.Qrom.SufCma.roundCharge) d

/-- At most `s` signing requests on every path. -/
def SigningRequestsAtMost (A : AdversaryPar) (s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk)
    (Quantum.Qrom.SufCma.cmdChargePar Quantum.Qrom.SufCma.signChargePar) s

/-- **leanSPHINCS is quantum SUF-CMA secure in the QROM against parallel adversaries with the
shape `sh`**: every parallel quantum adversary making at most `q` calls of `H` in at most `d`
rounds and at most `signatureLimit` signing requests forges with probability at most
`sh.eval q d`, for every `q`. -/
def ParallelQromSecure (sh : BoundShape) : Prop :=
  ∀ (q d : ℕ) (A : AdversaryPar), HashCallsAtMost A q → DepthAtMost A d →
    SigningRequestsAtMost A Sphincs.signatureLimit → winProbPar A ≤ sh.eval q d

/-- **The constants of PR 760's QROM closed form** (`sphincsQromDepthBound_le`, every `q`):
`a = 5.86`, `b = 2^-55`, `c = 257.3`, `e = 1.818 · 2^32`. -/
noncomputable def sphincsQromShape : BoundShape where
  depth := 5.86
  linear := (2 ^ 55)⁻¹
  sqrt := 257.3
  const := 1.818 * 2 ^ 32
  depth_nonneg := by norm_num
  linear_nonneg := by norm_num
  sqrt_nonneg := by norm_num
  const_nonneg := by norm_num

/-- **The QROM end statement**: an adversary making `q` calls of `H` in `d` rounds and at most
`1,182,000,000` signing requests forges with probability at most

`((5.86 · √(q · min(d, q)) + q / 2^55 + 257.3 · √q + 1.818 · 2^32) / 2^64)²`. -/
abbrev LeanSphincsParallelQromSecurity : Prop := ParallelQromSecure sphincsQromShape

/-- **leanSPHINCS against parallel quantum adversaries in the QROM**, from PR 760's
`leanSphincs_qrom_depth_security` and `sphincsQromDepthBound_le`. -/
theorem leanSphincsParallelQromSecurity : LeanSphincsParallelQromSecurity :=
  fun q d A hq hd hs ↦
    (Quantum.Qrom.Sphincs.leanSphincs_qrom_depth_security q d A hq hd hs).trans
      ((Quantum.Qrom.Sphincs.sphincsQromDepthBound_le q d).trans_eq rfl)

/-! ## Many users

Not on this branch: PR 760's multi-user coverage certificates (`Quantum.Qrom.Sphincs.Multi.CovMaxTab`)
are at the lifetime `1,182,000,000` and do not transfer to `2^29` without regeneration. The
multi-user statements are on `main`. -/

end SphincsQuantumSecurity.Qrom

end
