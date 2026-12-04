module

public import SphincsQuantumSecurity.EndStatement
public import SphincsQuantumSecurity.Tight
public import Quantum.Sphincs.Assembly.Depth.BoundValue

@[expose] public section

/-!
# The proof

leanVM PR 760's `Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security` is the parallel
quantum SUF-CMA theorem for the statement's leanSPHINCS over `keccakStateEquiv` with the bound
`sphincsQrpmDepthBound q d`, and `sphincsQrpmDepthBound_le` is its closed form for `q ≤ 2^88`:
`((1566 √(q · min(d, q)) + q / 2^25 + 641 √q + 57 · 2^30) / 2^64)²`. That closed form is
`sphincsBoundShape.eval q d`, so the two theorems give the end statement through
`ParallelQrpmSecure.of_quantumStronglyUnforgeablePar`.
-/

open scoped ENNReal
open Quantum.Sphincs.Assembly

namespace SphincsQuantumSecurity

/-- PR 760's closed form is the bound shape at its constants. -/
theorem sphincsQrpmDepthBound_le_eval {q d : ℕ} (hq : q ≤ sphincsCallRange) :
    sphincsQrpmDepthBound q d ≤ sphincsBoundShape.eval q d :=
  (sphincsQrpmDepthBound_le hq).trans <| le_of_eq <| by
    unfold BoundShape.eval sphincsBoundShape
    congr 1
    ring

/-- **leanSPHINCS is quantum SUF-CMA secure in the random-permutation model against parallel
adversaries**: at most `q ≤ 2^88` permutation calls in at most `d` rounds and at most
`signatureLimit` signing requests forge with probability at most
`((1566 √(q · min(d, q)) + q / 2^25 + 641 √q + 57 · 2^30) / 2^64)²`. -/
theorem leanSphincsParallelQrpmSecurity : LeanSphincsParallelQrpmSecurity :=
  ParallelQrpmSecure.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_eval hq

/-- `q · √(q · √q) = q^{7/4}` for `q ≥ 0`. -/
theorem mul_sqrt_mul_sqrt_eq_rpow {q : ℝ} (hq : 0 ≤ q) :
    q * √(q * √q) = q ^ (7 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow hq (Real.rpow_nonneg hq _),
    ← Real.rpow_mul hq]
  calc q * (q ^ (1 / 2 : ℝ) * q ^ ((1 / 2 : ℝ) * (1 / 2)))
      = q ^ (1 : ℝ) * q ^ (1 / 2 : ℝ) * q ^ ((1 / 2 : ℝ) * (1 / 2)) := by
        rw [Real.rpow_one]; ring
    _ = q ^ ((1 : ℝ) + 1 / 2 + (1 / 2 : ℝ) * (1 / 2)) := by
        rw [Real.rpow_add' hq (by norm_num), Real.rpow_add' hq (by norm_num)]
    _ = q ^ (7 / 4 : ℝ) := by norm_num

/-- The superlinear closed form is the shape at its constants. -/
theorem sphincsQrpmDepthBound_le_super_eval {q d : ℕ} (hq : q ≤ sphincsCallRange) :
    sphincsQrpmDepthBound q d ≤ sphincsSuperShape.eval q d :=
  (Tight.sphincsQrpmDepthBound_le_super hq).trans <| le_of_eq <| by
    unfold SuperShape.eval sphincsSuperShape
    rw [← mul_sqrt_mul_sqrt_eq_rpow (Nat.cast_nonneg q)]
    congr 1
    ring

/-- The `q ≤ 2^64` closed form is the shape at its constants. -/
theorem sphincsQrpmDepthBound_le_64_eval {q d : ℕ} (hq : q ≤ sphincsCallRange64) :
    sphincsQrpmDepthBound q d ≤ sphincsBoundShape64.eval q d :=
  (Tight.sphincsQrpmDepthBound_le_64 hq).trans <| le_of_eq <| by
    unfold BoundShape.eval sphincsBoundShape64
    congr 1
    ring

/-- **leanSPHINCS against parallel quantum adversaries, with the superlinear term**: at most
`q ≤ 2^88` permutation calls in at most `d` rounds and at most `signatureLimit` signing requests
forge with probability at most
`((1566 √(q · min(d, q)) + 642 √q + 231 q^{7/4} / 2^99 + 57 · 2^30) / 2^64)²`. -/
theorem leanSphincsParallelQrpmSecuritySuper : LeanSphincsParallelQrpmSecuritySuper :=
  ParallelQrpmSecureSuper.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_super_eval hq

/-- **leanSPHINCS against parallel quantum adversaries, `q ≤ 2^64`**: at most `q ≤ 2^64`
permutation calls in at most `d` rounds and at most `signatureLimit` signing requests forge with
probability at most `((1566 √(q · min(d, q)) + 642 √q + 57 · 2^30) / 2^64)²`. -/
theorem leanSphincsParallelQrpmSecurity64 : LeanSphincsParallelQrpmSecurity64 :=
  ParallelQrpmSecure.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_64_eval hq

/-- The theorems, proved. -/
theorem theorems : Theorems :=
  ⟨leanSphincsParallelQrpmSecurity, leanSphincsParallelQrpmSecuritySuper,
    leanSphincsParallelQrpmSecurity64⟩

end SphincsQuantumSecurity

end
