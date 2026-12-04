module

public import Quantum.Sphincs.Assembly.Depth.BoundValue
public import SphincsQuantumSecurity.Tight
public import SphincsQuantumSecurity.Proof

@[expose] public section

/-!
# The bound at the lifetime `2^29`

This branch builds leanVM PR 760's proof with `Sphincs.signatureLimit = 2^29` (`Statement/
LeanSphincs.lean`) and the coverage rate certified at that lifetime, `rhoCov = 4.61 · 10^-6`
(`Quantum.Sphincs.Coverage.coverCert`, kernel-checked at `N = 2^29`; at leanVM's `1,182,000,000`
the rate is `1.4726`). Everything else of the vendored proof is unchanged; its own closed form
(`sphincsQrpmDepthBound_le`, constant `1566`) still holds, since every numeric lemma is an upper
bound, but is loose: the coverage Half event's amplitude `√(24 · 2^16 · rhoCov) √(q d')` is now
`2.7 √(q d')` instead of `1522 √(q d')` (`advBDcov_le_l29`). This file redoes the closed form with
that term (`eventTermSphD_rpow_le_l29`, `sphincsQrpmDepthBound_le_of_l29`, copies of PR 760's
`Depth/BoundValue.lean` with the one constant changed) and `Tight.lean`'s derivation, giving

* `sphincsQrpmDepthBound_le_super_l29`, `q ≤ 2^88`:
  `((47 √(q d') + 642 √q + 231 q^{7/4} / 2^99 + 57 · 2^30) / 2^64)²`;
* `sphincsQrpmDepthBound_le_64_l29`, `q ≤ 2^64`: `((47 √(q d') + 642 √q + 57 · 2^30) / 2^64)²`;

`47 = 4.899 + 2.7 + 39` (the `h` rounds, the coverage, the hybrid). The end statements
`LeanSphincsParallelQrpmSecurityL29Super` and `…L29_64` are `ParallelQrpmSecureSuper` and
`ParallelQrpmSecure` at these shapes; `SigningRequestsAtMost A Sphincs.signatureLimit` is at this
branch's `2^29`. The floor `57 · 2^30` is kept from the full-lifetime derivation (it is smaller at
`2^29`, but only matters for `q < 2^50`).
-/

open scoped ENNReal
open Quantum QuantumRuntime Quantum.Sponge Sphincs Quantum.Sphincs.Assembly
open Quantum.Xmss (X Z)
open Quantum.Xmss.Assembly (rpow_inv_two_le_ofReal sq_add_rpow_inv_two_le pow_two_rpow_inv_two
  inv_two_pow_eq_ofReal)
open SphincsQuantumSecurity.Tight (superTerm_le superTerm_le_64 clsBoundSD_rpow_le_cube gradeS
  gradeS_nonneg shiftQ sqrt_le_of_le_sq)

namespace SphincsQuantumSecurity.Lifetime

/-- The branch's lifetime is `2^29`. -/
theorem signatureLimit_eq : Sphincs.signatureLimit = 2 ^ 29 := by decide

/-- The branch's certified coverage rate is `4.61 · 10^-6`. -/
theorem rhoCov_eq : Quantum.Sphincs.rhoCov = 461 / 100000000 := rfl

set_option exponentiation.threshold 1100 in
/-- **The coverage term at depth `d`, at the lifetime `2^29`**:
`√(advBD q d² covPS) ≤ (2.7 √(q d') + 2^20) 2^-64` (`√(24 · 2^16 · 4.61 · 10^-6) = 2.69`). -/
theorem advBDcov_le_l29 (q d : ℕ) :
    (advBD q d ^ 2 * covPS) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (27 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 2 ^ 20 / 2 ^ 64) := by
  have hX : (0 : ℝ) ≤ (q : ℝ) * (min d q : ℕ) := by positivity
  have hsq := Real.sq_sqrt hX
  have hm := Real.sqrt_nonneg ((q : ℝ) * (min d q : ℕ))
  have hc : covPS ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (5498 / 10000 / 2 ^ 64) := by
    refine rpow_inv_two_le_ofReal (r := 3022 / 10000 / 2 ^ 128) (by positivity) ?_ (by norm_num)
    unfold covPS
    simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow,
      ← ENNReal.ofReal_mul]
    exact ENNReal.ofReal_le_ofReal (by norm_num [Quantum.Sphincs.rhoCov])
  have h24 : (6 * ((2 * min d q : ℕ) : ℝ≥0∞) * ((2 * q : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (4899 / 1000 * √((q : ℝ) * (min d q : ℕ))) := by
    refine rpow_inv_two_le_ofReal (r := 24 * ((q : ℝ) * (min d q : ℕ))) (by positivity) ?_ ?_
    · simp (disch := positivity) only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      ring
    · rw [mul_pow, hsq]
      nlinarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), pow_two_rpow_inv_two]
  unfold advBD
  rw [verifyBlocks_eq]
  grw [h24, hc]
  simp (disch := positivity) only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have hm' := Real.sqrt_nonneg ((q : ℝ) * min (d : ℝ) q)
  nlinarith

set_option exponentiation.threshold 1100 in
/-- **The square-rooted event term at depth `d`, at the lifetime `2^29`** (PR 760's
`eventTermSphD_rpow_le` with the coverage term `2.7 √(q d')`). -/
theorem eventTermSphD_rpow_le_l29 {q d : ℕ} (hq : q ≤ 2 ^ 88) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : clsBoundSD q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal K) :
    eventTermSphD q d ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal
      (4899 / 1000 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + q / 2 ^ 111 + 2711 / 2 ^ 64 +
        (27 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 2 ^ 20 / 2 ^ 64) +
        (K + 1 / 2 ^ 49) + 3 / 2 ^ 33) := by
  have hs := rpow_inv_two_le_ofReal (a := 3 / 2 ^ 33) (by positivity) restSph_le (by norm_num)
  have hv := rpow_inv_two_le_ofReal (a := 1 / 2 ^ 49) (by positivity)
    (verSD_le (hq.trans (by norm_num))) (by norm_num)
  have hcv : (clsBoundSD q + (verLinSD q + ((3 * verifyBlocks : ℕ) : ℝ≥0∞) * covPS)) ^
      (2⁻¹ : ℝ) ≤ ENNReal.ofReal (K + 1 / 2 ^ 49) := by
    rw [ENNReal.ofReal_add hK0 (by positivity)]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
      (add_le_add hK hv)
  have e : eventTermSphD q d = (advAD q d + (advBD q d ^ 2 * covPS) ^ (2⁻¹ : ℝ) +
      (clsBoundSD q + (verLinSD q + ((3 * verifyBlocks : ℕ) : ℝ≥0∞) * covPS)) ^ (2⁻¹ : ℝ)) ^ 2 +
      (ENNReal.ofReal (readError X Z verifyBlocks verifyBlocks verifyBlocks) +
        ENNReal.ofReal (1 / 2 ^ 189) + ENNReal.ofReal (hConflictCap signatureLimit) +
        2 * goodESCap + ENNReal.ofReal (1 / 2 ^ 777) + winChgCap + stageCap) := by
    unfold eventTermSphD eventTermSphG eventTermG
    simp only [add_assoc]
  rw [e]
  refine (sq_add_rpow_inv_two_le _ _).trans ((add_le_add (add_le_add (add_le_add (advAD_le hq)
    (advBDcov_le_l29 q d)) hcv) hs).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **The closed form from a real bound on the classical cap, at the lifetime `2^29`** (PR 760's
`sphincsQrpmDepthBound_le_of` with the coverage term `2.7 √(q d')`). -/
theorem sphincsQrpmDepthBound_le_of_l29 {q d : ℕ} (hq : q ≤ 2 ^ 88) {K F : ℝ} (hK0 : 0 ≤ K)
    (hK : clsBoundSD q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal K)
    (hF : 4899 / 1000 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + q / 2 ^ 111 + 2711 / 2 ^ 64 +
        (27 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 2 ^ 20 / 2 ^ 64) +
        (K + 1 / 2 ^ 49) + 3 / 2 ^ 33 +
        (39 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 30 / 2 ^ 34) ≤ F - 1 / 2 ^ 34) :
    sphincsQrpmDepthBound q d ≤ ENNReal.ofReal (F ^ 2) := by
  have h1 := eventTermSphD_rpow_le_l29 (d := d) hq hK0 hK
  have h2 := hybTermSD_le q d
  have h3 := stageCap_le
  have hm := Real.sqrt_nonneg ((q : ℝ) * (min d q : ℕ))
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : (4899 / 1000 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + q / 2 ^ 111 + 2711 / 2 ^ 64 +
        (27 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 2 ^ 20 / 2 ^ 64) +
        (K + 1 / 2 ^ 49) + 3 / 2 ^ 33 +
        (39 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 30 / 2 ^ 34)) ^ 2 + 1 / 2 ^ 126 ≤ F ^ 2 := by
    have h0 : (0 : ℝ) ≤ 4899 / 1000 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + q / 2 ^ 111 +
        2711 / 2 ^ 64 + (27 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 2 ^ 20 / 2 ^ 64) +
        (K + 1 / 2 ^ 49) + 3 / 2 ^ 33 +
        (39 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 + 30 / 2 ^ 34) := by positivity
    calc _ ≤ (F - 1 / 2 ^ 34) ^ 2 + 1 / 2 ^ 126 := by gcongr
      _ ≤ F ^ 2 := by nlinarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsq)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold sphincsQrpmDepthBound
  gcongr

set_option exponentiation.threshold 1100 in
/-- **The depth-aware bound at the lifetime `2^29`, with the superlinear term**: for `q ≤ 2^88`,
`sphincsQrpmDepthBound q d ≤ ((47 √(q d') + 642 √q + 231 q √(q √q) / 2^99 + 57 · 2^30) / 2^64)²`.
-/
theorem sphincsQrpmDepthBound_le_super_l29 {q d : ℕ} (hq : q ≤ 2 ^ 88) :
    sphincsQrpmDepthBound q d ≤ ENNReal.ofReal (((47 * √((q : ℝ) * (min d q : ℕ)) +
      642 * √(q : ℝ) + 231 * q * √((q : ℝ) * √(q : ℝ)) / 2 ^ 99 + 57 * 2 ^ 30) / 2 ^ 64) ^ 2) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq' : (q : ℝ) ≤ 2 ^ 88 := by exact_mod_cast hq
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0
  have hs44 : √(q : ℝ) ≤ 2 ^ 44 :=
    sqrt_le_of_le_sq (by norm_num) (by rw [show ((2 : ℝ) ^ 44) ^ 2 = 2 ^ 88 by norm_num]; exact hq')
  have hq44 : (q : ℝ) ≤ 2 ^ 44 * √(q : ℝ) :=
    calc (q : ℝ) = √(q : ℝ) * √(q : ℝ) := hsq.symm
      _ ≤ 2 ^ 44 * √(q : ℝ) := mul_le_mul_of_nonneg_right hs44 hs0
  have hm0 := Real.sqrt_nonneg ((q : ℝ) * (min d q : ℕ))
  have hqs0 : 0 ≤ (q : ℝ) * √((q : ℝ) * √(q : ℝ)) := by positivity
  have hsup := superTerm_le q
  have hS0 := gradeS_nonneg q
  have hK0 : (0 : ℝ) ≤ (641 * √(q : ℝ) + 19 * 2 ^ 30) / 2 ^ 64 + q / 2 ^ 115 +
      191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) / 2 ^ 163 := by
    unfold shiftQ
    positivity
  refine sphincsQrpmDepthBound_le_of_l29 hq hK0 (clsBoundSD_rpow_le_cube hq) ?_
  linarith

set_option exponentiation.threshold 1100 in
/-- **The depth-aware bound at the lifetime `2^29`, for `q ≤ 2^64`**:
`sphincsQrpmDepthBound q d ≤ ((47 √(q d') + 642 √q + 57 · 2^30) / 2^64)²`. -/
theorem sphincsQrpmDepthBound_le_64_l29 {q d : ℕ} (hq : q ≤ 2 ^ 64) :
    sphincsQrpmDepthBound q d ≤ ENNReal.ofReal (((47 * √((q : ℝ) * (min d q : ℕ)) +
      642 * √(q : ℝ) + 57 * 2 ^ 30) / 2 ^ 64) ^ 2) := by
  have hq88 : q ≤ 2 ^ 88 := hq.trans (by norm_num)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hq' : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0
  have hs32 : √(q : ℝ) ≤ 2 ^ 32 :=
    sqrt_le_of_le_sq (by norm_num) (by rw [show ((2 : ℝ) ^ 32) ^ 2 = 2 ^ 64 by norm_num]; exact hq')
  have hq32 : (q : ℝ) ≤ 2 ^ 32 * √(q : ℝ) :=
    calc (q : ℝ) = √(q : ℝ) * √(q : ℝ) := hsq.symm
      _ ≤ 2 ^ 32 * √(q : ℝ) := mul_le_mul_of_nonneg_right hs32 hs0
  have hm0 := Real.sqrt_nonneg ((q : ℝ) * (min d q : ℕ))
  have hsup := superTerm_le_64 hq
  have hS0 := gradeS_nonneg q
  have hK0 : (0 : ℝ) ≤ (641 * √(q : ℝ) + 19 * 2 ^ 30) / 2 ^ 64 + q / 2 ^ 115 +
      191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) / 2 ^ 163 := by
    unfold shiftQ
    positivity
  refine sphincsQrpmDepthBound_le_of_l29 hq88 hK0 (clsBoundSD_rpow_le_cube hq88) ?_
  linarith

/-! ## The end statements at the lifetime `2^29` -/

/-- The shape with the superlinear term at the lifetime `2^29`: `47`, `642`, `231`, `57 · 2^30`. -/
noncomputable def sphincsSuperShapeL29 : SuperShape where
  depth := 47
  sqrt := 642
  super := 231
  const := 57 * 2 ^ 30
  depth_nonneg := by norm_num
  sqrt_nonneg := by norm_num
  super_nonneg := by norm_num
  const_nonneg := by norm_num

/-- The shape for `q ≤ 2^64` at the lifetime `2^29`: `47`, `0`, `642`, `57 · 2^30`. -/
noncomputable def sphincsBoundShape64L29 : BoundShape where
  depth := 47
  linear := 0
  sqrt := 642
  const := 57 * 2 ^ 30
  depth_nonneg := by norm_num
  linear_nonneg := by norm_num
  sqrt_nonneg := by norm_num
  const_nonneg := by norm_num

/-- **The end statement at the lifetime `2^29`, `q ≤ 2^88`**: an adversary making `q ≤ 2^88`
permutation calls in `d` rounds and at most `2^29` signing requests forges with probability at
most `((47 √(q · min(d, q)) + 642 √q + 231 q^{7/4} / 2^99 + 57 · 2^30) / 2^64)²`. -/
abbrev LeanSphincsParallelQrpmSecurityL29Super : Prop :=
  ParallelQrpmSecureSuper sphincsSuperShapeL29 sphincsCallRange

/-- **The end statement at the lifetime `2^29`, `q ≤ 2^64`**: an adversary making `q ≤ 2^64`
permutation calls in `d` rounds and at most `2^29` signing requests forges with probability at
most `((47 √(q · min(d, q)) + 642 √q + 57 · 2^30) / 2^64)²`. -/
abbrev LeanSphincsParallelQrpmSecurityL29_64 : Prop :=
  ParallelQrpmSecure sphincsBoundShape64L29 sphincsCallRange64

theorem sphincsQrpmDepthBound_le_super_eval_l29 {q d : ℕ} (hq : q ≤ sphincsCallRange) :
    sphincsQrpmDepthBound q d ≤ sphincsSuperShapeL29.eval q d :=
  (sphincsQrpmDepthBound_le_super_l29 hq).trans <| le_of_eq <| by
    unfold SuperShape.eval sphincsSuperShapeL29
    rw [← mul_sqrt_mul_sqrt_eq_rpow (Nat.cast_nonneg q)]
    congr 1
    ring

theorem sphincsQrpmDepthBound_le_64_eval_l29 {q d : ℕ} (hq : q ≤ sphincsCallRange64) :
    sphincsQrpmDepthBound q d ≤ sphincsBoundShape64L29.eval q d :=
  (sphincsQrpmDepthBound_le_64_l29 hq).trans <| le_of_eq <| by
    unfold BoundShape.eval sphincsBoundShape64L29
    congr 1
    ring

/-- **leanSPHINCS with the lifetime `2^29` against parallel quantum adversaries, `q ≤ 2^88`.** -/
theorem leanSphincsParallelQrpmSecurityL29Super : LeanSphincsParallelQrpmSecurityL29Super :=
  ParallelQrpmSecureSuper.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_super_eval_l29 hq

/-- **leanSPHINCS with the lifetime `2^29` against parallel quantum adversaries, `q ≤ 2^64`.** -/
theorem leanSphincsParallelQrpmSecurityL29_64 : LeanSphincsParallelQrpmSecurityL29_64 :=
  ParallelQrpmSecure.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_64_eval_l29 hq

end SphincsQuantumSecurity.Lifetime

end
