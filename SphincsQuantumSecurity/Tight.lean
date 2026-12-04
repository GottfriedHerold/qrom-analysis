module

public import Quantum.Sphincs.Assembly.Depth.BoundValue

@[expose] public section

/-!
# A tighter closed form of the depth-aware leanSPHINCS QRPM bound

PR 760's closed form `sphincsQrpmDepthBound_le` bounds the classical cap `clsBoundSD q` by
`(641 √q + 7 · 2^-28 q + 19 · 2^30) / 2^64` (`clsBoundSD_rpow_le`). Its linear term comes from the
`RecJ` program-jump weight `2 encGamma q · 6q · rjS`, whose sponge charge
`rjS = rjN (2 √(6 epsQ) + 6 epsQ)` grows like `(6q + 2^66)^{3/2}` through the capacity rate
`epsQ ≤ 37 (6q + 2^66)³ / 2^512` (`epsS_le_cube`); the closed form replaces it by its value at
`q = 2^88` (`rjS_le_linS`: `rjS ≤ 5 · 2^-74`), which turns a `q^{7/4}` term into `q`.

Here the term is kept at its true growth. With `S = 6q + 2^66`:

* `spongeRate_le_cube`: `2 √(6 epsQ) + 6 epsQ ≤ 30 S √S / 2^256` for `q ≤ 2^88`;
* `encInSD_le_rate`: the Enc term of `clsBoundSD` for any bound `R` on the sponge rate:
  at most `(636 · 2^-64)² q + 12.001 · 2^-70 q S R + (9 · 2^-34)²`;
* `clsBoundSD_rpow_le_rate`: `√clsBoundSD q ≤ (642 √q + 19 · 2^30) / 2^64 + 3.47 √(q S R) / 2^35`;
* `clsBoundSD_rpow_le_cube`: at `R = 30 S √S / 2^256`:
  `√clsBoundSD q ≤ (642 √q + 19 √q · S · √√S / 2^99 + 19 · 2^30) / 2^64`.

The closed forms, through PR 760's `sphincsQrpmDepthBound_le_of`:

* `sphincsQrpmDepthBound_le_super`, for `q ≤ 2^88`:
  `((1566 √(q d') + 642 √q + 231 q^{7/4} / 2^99 + 57 · 2^30) / 2^64)²`, against PR 760's
  `((1566 √(q d') + 641 √q + q / 2^25 + 57 · 2^30) / 2^64)²`: the depth-independent term is
  `231 q^{3/4} / 2^99 · q`, below `q / 2^25` on the whole range (equal at `q = 2^88`);
* `sphincsQrpmDepthBound_le_64`, for `q ≤ 2^64`: `((1566 √(q d') + 642 √q + 57 · 2^30) / 2^64)²`,
  no depth-independent term beyond `√q`.
-/

open scoped ENNReal

open Quantum QuantumRuntime Quantum.Sponge Sphincs Quantum.Sphincs.Assembly
open Quantum.Xmss (X Z)
open Quantum.Xmss.Assembly (rpow_inv_two_le_ofReal sq_add_rpow_inv_two_le pow_two_rpow_inv_two
  sqrt_six_le card_Z two_div_card_X_le two_div_card_Z_le)

namespace SphincsQuantumSecurity.Tight

/-- The grade bound `S = 6q + 2^66` as a real. -/
noncomputable abbrev gradeS (q : ℕ) : ℝ := 6 * q + 2 ^ 66

theorem gradeS_pos (q : ℕ) : 0 < gradeS q := by unfold gradeS; positivity

theorem gradeS_nonneg (q : ℕ) : 0 ≤ gradeS q := (gradeS_pos q).le

/-! ## The sponge rate at its true growth -/

set_option exponentiation.threshold 1100 in
/-- **The sponge rate**: `2 √(6 epsQ) + 6 epsQ ≤ 30 S √S / 2^256` for `q ≤ 2^88`
(`√(6 · 37) ≤ 14.9`, the quadratic part at most `2.45 · 2^-117` of the root). -/
theorem spongeRate_le_cube {q : ℕ} (hq : q ≤ 2 ^ 88) :
    2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤
      30 * gradeS q * √(gradeS q) / 2 ^ 256 := by
  set e := epsQ (6 * q + clsCap) progCap with he_def
  have he0 : 0 ≤ e := epsQ_nonneg _ _
  have hcube : e ≤ 37 * gradeS q ^ 3 / 2 ^ 512 := epsS_le_cube q
  have hS0 := gradeS_nonneg q
  have hsS := Real.sqrt_nonneg (gradeS q)
  have hsq : √(gradeS q) ^ 2 = gradeS q := Real.sq_sqrt hS0
  -- `√(6e) ≤ √222 · S √S / 2^256`, with `√222 ≤ 14.9`
  have h1 : √(6 * e) ≤ 149 / 10 * gradeS q * √(gradeS q) / 2 ^ 256 := by
    have h6e : 6 * e ≤ (149 / 10 * gradeS q * √(gradeS q) / 2 ^ 256) ^ 2 := by
      calc 6 * e ≤ 6 * (37 * gradeS q ^ 3 / 2 ^ 512) := by gcongr
        _ = 222 * gradeS q ^ 3 / 2 ^ 512 := by ring
        _ ≤ (149 / 10) ^ 2 * gradeS q ^ 3 / 2 ^ 512 := by
            gcongr
            norm_num
        _ = (149 / 10 * gradeS q * √(gradeS q) / 2 ^ 256) ^ 2 := by
            have e : (149 / 10 * gradeS q * √(gradeS q) / 2 ^ 256) ^ 2 =
                (149 / 10) ^ 2 * gradeS q ^ 2 * √(gradeS q) ^ 2 / 2 ^ 512 := by ring
            rw [e, hsq]
            ring
    exact (Real.sqrt_le_sqrt h6e).trans_eq (Real.sqrt_sq (by positivity))
  -- the quadratic part: `6e = √(6e) · √(6e) ≤ √(6e) · (2.45 · 2^-117)`
  have h2 : √(6 * e) ≤ 49 / 20 * (2 ^ 117 : ℝ)⁻¹ := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul sqrt_six_le (sqrt_epsS_le hq) (Real.sqrt_nonneg _) (by norm_num)
  have hs0 := Real.sqrt_nonneg (6 * e)
  have h4 : 6 * e ≤ √(6 * e) * (49 / 20 * (2 ^ 117 : ℝ)⁻¹) :=
    calc 6 * e = √(6 * e) * √(6 * e) := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ √(6 * e) * (49 / 20 * (2 ^ 117 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h2 hs0
  have h5 : 0 ≤ gradeS q * √(gradeS q) := by positivity
  nlinarith

/-- `kapS ≤ S · R` for any bound `R` on the sponge rate. -/
theorem kapS_le_rate {q : ℕ} {R : ℝ}
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    kapS (6 * q + clsCap) progCap ≤ gradeS q * R := by
  have hb0 : 0 ≤ 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap := by
    have := epsQ_nonneg (6 * q + clsCap) progCap
    positivity
  unfold kapS
  exact mul_le_mul (potCap_le_linS q) hR hb0 (gradeS_nonneg q)

/-- `rjS ≤ 2^43 · R` for any bound `R` on the sponge rate. -/
theorem rjS_le_rate {q : ℕ} {R : ℝ}
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    rjS (6 * q + clsCap) progCap ≤ 2 ^ 43 * R := by
  have hb0 : 0 ≤ 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap := by
    have := epsQ_nonneg (6 * q + clsCap) progCap
    positivity
  unfold rjS
  exact mul_le_mul rjN_le hR hb0 (by positivity)

set_option exponentiation.threshold 1100 in
/-- **The read rate from the sponge rate**: `epsQ + 2/|X| + 2/|Z| + 2 √epsQ ≤ 0.41 R + 2^-510`
when `2 √(6 epsQ) + 6 epsQ ≤ R`, for `q ≤ 2^88` (`√epsQ ≤ R / (2 √6)` and `epsQ ≤ 2^-117 √epsQ`). -/
theorem readRate_le_rate {q : ℕ} (hq : q ≤ 2 ^ 88) {R : ℝ}
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    epsQ (6 * q + clsCap) progCap + (2 / Fintype.card X + 2 / Fintype.card Z) +
      2 * √(epsQ (6 * q + clsCap) progCap) ≤ 41 / 100 * R + (2 ^ 510 : ℝ)⁻¹ := by
  set e := epsQ (6 * q + clsCap) progCap with he_def
  have he0 : 0 ≤ e := epsQ_nonneg _ _
  have hs0 := Real.sqrt_nonneg e
  have hX := two_div_card_X_le
  have hZ := two_div_card_Z_le
  have h117 : √e ≤ (2 ^ 117 : ℝ)⁻¹ := sqrt_epsS_le hq
  -- `√(6e) = √6 √e ≥ 2.44 √e`
  have h6 : 244 / 100 * √e ≤ √(6 * e) := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ hs0
    rw [show (244 / 100 : ℝ) = √((244 / 100) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he1 : e ≤ √e * (2 ^ 117 : ℝ)⁻¹ :=
    calc e = √e * √e := (Real.mul_self_sqrt he0).symm
      _ ≤ √e * (2 ^ 117 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h117 hs0
  have h2 : 0 ≤ 6 * e := by positivity
  have hsq : √e ≤ R / (488 / 100) := by
    have : 488 / 100 * √e ≤ R := by linarith
    rwa [le_div_iff₀ (by norm_num), mul_comm]
  linarith

set_option exponentiation.threshold 1100 in
/-- `kapR6 ≤ S (0.41 R + 2^-510) + 3 · 2^-511`. -/
theorem kapR6_le_rate {q : ℕ} (hq : q ≤ 2 ^ 88) {R : ℝ}
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    kapR6 (6 * q + clsCap) progCap ≤
      gradeS q * (41 / 100 * R + (2 ^ 510 : ℝ)⁻¹) + 3 * (2 ^ 511 : ℝ)⁻¹ := by
  have hb := readRate_le_rate hq hR
  have hb0 : 0 ≤ epsQ (6 * q + clsCap) progCap + (2 / Fintype.card X + 2 / Fintype.card Z) +
      2 * √(epsQ (6 * q + clsCap) progCap) := by
    have := epsQ_nonneg (6 * q + clsCap) progCap
    positivity
  have hX := two_div_card_X_le
  have h6 : 6 / (Fintype.card X : ℝ) = 3 * (2 / Fintype.card X) := by ring
  unfold kapR6
  rw [h6]
  have := mul_le_mul (potCap_le_linS q) hb hb0 (gradeS_nonneg q)
  linarith

set_option exponentiation.threshold 1100 in
/-- `rjR ≤ 2^43 (0.41 R + 2^-510)`. -/
theorem rjR_le_rate {q : ℕ} (hq : q ≤ 2 ^ 88) {R : ℝ}
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    rjR (6 * q + clsCap) progCap ≤ 2 ^ 43 * (41 / 100 * R + (2 ^ 510 : ℝ)⁻¹) := by
  have hb := readRate_le_rate hq hR
  have hb0 : 0 ≤ epsQ (6 * q + clsCap) progCap + (2 / Fintype.card X + 2 / Fintype.card Z) +
      2 * √(epsQ (6 * q + clsCap) progCap) := by
    have := epsQ_nonneg (6 * q + clsCap) progCap
    positivity
  unfold rjR
  exact mul_le_mul rjN_le hb hb0 (by positivity)

/-! ## The Enc term at the exact rate -/

set_option exponentiation.threshold 4096 in
/-- **The Enc term of `clsBoundSD` at the rate `R`** (PR 760's `encInSD_le` with `kapS`, `rjS`,
`kapR6`, `rjR` bounded through `R` instead of their values at `q = 2^88`): at most
`(636 · 2^-64)² q + (12.001 · 2^-70 q + 0.033) S R + q² 2^-230 + (9 · 2^-34)²`. -/
theorem encInSD_le_rate {q : ℕ} (hq : q ≤ 2 ^ 88) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    encECAt (nW progCap + (6 * q + clsCap)) q + 2 * encBeta q * flipCapS q cfEps +
        2 * encGamma q * (kfCapAt (nW progCap + (6 * q + clsCap)) +
          recCapS q (kfCapAt (nW progCap + (6 * q + clsCap)))) ≤
      ENNReal.ofReal ((636 / 2 ^ 64) ^ 2 * q +
        (12001 / 1000 / 2 ^ 70 * q + 33 / 1000) * gradeS q * R + q ^ 2 / 2 ^ 230 +
        (9 / 2 ^ 34) ^ 2) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hS : ENNReal.ofReal (kapS (6 * q + clsCap) progCap) ≤ ENNReal.ofReal (gradeS q * R) :=
    ENNReal.ofReal_le_ofReal (kapS_le_rate hR)
  have hR6 : ENNReal.ofReal (kapR6 (6 * q + clsCap) progCap) ≤
      ENNReal.ofReal (gradeS q * (41 / 100 * R + (2 ^ 510 : ℝ)⁻¹) + 3 * (2 ^ 511 : ℝ)⁻¹) :=
    ENNReal.ofReal_le_ofReal (kapR6_le_rate hq hR)
  have hRR : ENNReal.ofReal (kapRRAt (nW progCap + (6 * q + clsCap))) ≤
      ENNReal.ofReal (3 / 2 ^ 208 * (6 * q + 2 ^ 66) + (2 ^ 148 : ℝ)⁻¹) :=
    ENNReal.ofReal_le_ofReal (kapRRAt_le_linS hq)
  have hrS : ENNReal.ofReal (rjS (6 * q + clsCap) progCap) ≤ ENNReal.ofReal (2 ^ 43 * R) :=
    ENNReal.ofReal_le_ofReal (rjS_le_rate hR)
  have hrR : ENNReal.ofReal (rjR (6 * q + clsCap) progCap) ≤
      ENNReal.ofReal (2 ^ 43 * (41 / 100 * R + (2 ^ 510 : ℝ)⁻¹)) :=
    ENNReal.ofReal_le_ofReal (rjR_le_rate hq hR)
  have hF := flipCapS_le_88 hq
  have hB := kfCapAt_le hq
  have hN : ENNReal.ofReal (3 * ((nW progCap + (6 * q + clsCap) : ℕ) : ℝ)) ≤
      ENNReal.ofReal (3 * (6 * q + 2 ^ 66)) :=
    ENNReal.ofReal_le_ofReal (by linarith [gradeS_le_lin q])
  have hP : (potCap (6 * q + clsCap) progCap : ℝ≥0∞) ≤ ENNReal.ofReal (6 * q + 2 ^ 66) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (potCap_le_linS q)
  have hc : (clsCap : ℝ≥0∞) ≤ ENNReal.ofReal (40 * 2 ^ 60) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal clsCap_le_sph
  have hn : (rjN progCap : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 43) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal rjN_le
  have h6p : ((6 * q + progCap : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (6 * q + 3 * 2 ^ 40) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    linarith [progCap_le_sph]
  have h6 : ((6 * q : ℕ) : ℝ≥0∞) = ENNReal.ofReal (6 * q) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hZ2 : ENNReal.ofReal (2 / Fintype.card Z) = ENNReal.ofReal (2 / 2 ^ 512) := by
    rw [card_Z, Nat.cast_pow, Nat.cast_ofNat]
  unfold encECAt recCapS encE0 encBeta encGamma encDelta
  rw [h6, hZ2]
  grw [h6p, hS, hR6, hRR, hrS, hrR, hF, hB, hN, hP, hc, hn]
  simp (disch := positivity) only [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
  have hqR : (0 : ℝ) ≤ (q : ℝ) * R := by positivity
  have hq2R : (0 : ℝ) ≤ (q : ℝ) ^ 2 * R := by positivity
  unfold gradeS
  ring_nf
  ring_nf at hq2 hqR hq2R
  linarith

/-! ## The square-rooted classical cap -/

theorem sum_sq_le_sq_sum {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg hb hc,
    mul_nonneg hb hd, mul_nonneg hc hd]

/-- The shifted call count of the superlinear term: `q + 2.85 · 2^60` (the `clsCap · rjR` part of
the `RecJ` weight, `0.033 S R`, folded into the `q S R` term). -/
noncomputable abbrev shiftQ (q : ℕ) : ℝ := q + 285 / 100 * 2 ^ 60

set_option exponentiation.threshold 1100 in
/-- **The classical cap at the rate `R`**: `√clsBoundSD q ≤ (641 √q + 19 · 2^30) / 2^64 +
q / 2^115 + 3.47 √((q + 2.85 · 2^60) S R) / 2^35` for `q ≤ 2^88`. -/
theorem clsBoundSD_rpow_le_rate {q : ℕ} (hq : q ≤ 2 ^ 88) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 2 * √(6 * epsQ (6 * q + clsCap) progCap) + 6 * epsQ (6 * q + clsCap) progCap ≤ R) :
    clsBoundSD q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal ((641 * √(q : ℝ) + 19 * 2 ^ 30) / 2 ^ 64 +
      q / 2 ^ 115 + 347 / 100 * √(shiftQ q * gradeS q * R) / 2 ^ 35) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : √(q : ℝ) ^ 2 = q := Real.sq_sqrt hq0
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hSR : 0 ≤ gradeS q * R := mul_nonneg (gradeS_nonneg q) hR0
  have hv0 := Real.sqrt_nonneg (shiftQ q * gradeS q * R)
  have hv : √(shiftQ q * gradeS q * R) ^ 2 = shiftQ q * gradeS q * R :=
    Real.sq_sqrt (by unfold shiftQ; positivity)
  have hE := rpow_inv_two_le_ofReal
    (a := 636 * √(q : ℝ) / 2 ^ 64 + 347 / 100 * √(shiftQ q * gradeS q * R) / 2 ^ 35 +
      q / 2 ^ 115 + 9 / 2 ^ 34)
    (by positivity) (encInSD_le_rate hq hR0 hR) (by
      refine le_trans ?_ (sum_sq_le_sq_sum (by positivity) (by positivity) (by positivity)
        (by positivity))
      have e1 : (636 * √(q : ℝ) / 2 ^ 64) ^ 2 = (636 / 2 ^ 64) ^ 2 * √(q : ℝ) ^ 2 := by ring
      have e2 : (347 / 100 * √(shiftQ q * gradeS q * R) / 2 ^ 35) ^ 2 =
          (347 / 100 / 2 ^ 35) ^ 2 * √(shiftQ q * gradeS q * R) ^ 2 := by ring
      rw [e1, e2, hsq, hv]
      have hqR : (0 : ℝ) ≤ q * R := by positivity
      have hq2R : (0 : ℝ) ≤ (q : ℝ) ^ 2 * R := by positivity
      unfold shiftQ gradeS
      ring_nf
      ring_nf at hqR hq2R
      linarith)
  have hF := rpow_inv_two_le_ofReal (a := 49 / 20 * √(q : ℝ) / 2 ^ 63 + 9 / 2 ^ 34)
    (by positivity) (flipCapS_le_88 hq) (by nlinarith)
  have hP := rpow_inv_two_le_ofReal (a := 1 / 2 ^ 96) (by positivity) (kfCapAt_le hq)
    (by norm_num)
  unfold clsBoundSD clsBoundAt
  refine (sq_add_rpow_inv_two_le _ _).trans ((add_le_add (add_le_add hE hF) hP).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  ring_nf
  linarith

/-- `√x ≤ a` from `x ≤ a²`, `a ≥ 0`. -/
theorem sqrt_le_of_le_sq {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ a ^ 2) : √x ≤ a :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq ha)

/-- `√√x ≤ a` from `x ≤ a⁴`, `a ≥ 0`. -/
theorem sqrt_sqrt_le_of_le_pow {x a : ℝ} (ha : 0 ≤ a) (h : x ≤ a ^ 4) : √(√x) ≤ a :=
  sqrt_le_of_le_sq ha (sqrt_le_of_le_sq (by positivity) (by rw [← pow_mul]; exact h))

set_option exponentiation.threshold 1100 in
/-- **The classical cap at the exact rate** `R = 30 S √S / 2^256`:
`√clsBoundSD q ≤ (641 √q + 19 · 2^30) / 2^64 + q / 2^115 + 19.1 √(q + 2.85 · 2^60) · S · √√S / 2^163`
for `q ≤ 2^88`. -/
theorem clsBoundSD_rpow_le_cube {q : ℕ} (hq : q ≤ 2 ^ 88) :
    clsBoundSD q ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal ((641 * √(q : ℝ) + 19 * 2 ^ 30) / 2 ^ 64 +
      q / 2 ^ 115 + 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) / 2 ^ 163) := by
  have hS0 := gradeS_nonneg q
  have hR0 : 0 ≤ 30 * gradeS q * √(gradeS q) / 2 ^ 256 := by positivity
  refine (clsBoundSD_rpow_le_rate hq hR0 (spongeRate_le_cube hq)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsh0 : 0 ≤ shiftQ q := by unfold shiftQ; positivity
  have hw0 : 0 ≤ √(shiftQ q) * gradeS q * √(√(gradeS q)) := by positivity
  -- `√(shiftQ · S · R) ≤ 5.504 · √shiftQ · S · √√S / 2^128`
  have key : √(shiftQ q * gradeS q * (30 * gradeS q * √(gradeS q) / 2 ^ 256)) ≤
      5504 / 1000 * (√(shiftQ q) * gradeS q * √(√(gradeS q))) / 2 ^ 128 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    have h1 : √(shiftQ q) ^ 2 = shiftQ q := Real.sq_sqrt hsh0
    have h2 : √(√(gradeS q)) ^ 2 = √(gradeS q) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e : (5504 / 1000 * (√(shiftQ q) * gradeS q * √(√(gradeS q))) / 2 ^ 128) ^ 2 =
        (5504 / 1000) ^ 2 * √(shiftQ q) ^ 2 * gradeS q ^ 2 * √(√(gradeS q)) ^ 2 / 2 ^ 256 := by
      ring
    rw [e, h1, h2]
    have h3 : 0 ≤ shiftQ q * gradeS q ^ 2 * √(gradeS q) := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 347 / 100)
  have h4 : 347 / 100 * (5504 / 1000 * (√(shiftQ q) * gradeS q * √(√(gradeS q))) / 2 ^ 128) /
      2 ^ 35 ≤ 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) / 2 ^ 163 := by
    have e1 : 347 / 100 * (5504 / 1000 * (√(shiftQ q) * gradeS q * √(√(gradeS q))) / 2 ^ 128) /
        2 ^ 35 = (347 / 100 * (5504 / 1000) / 2 ^ 163) *
          (√(shiftQ q) * gradeS q * √(√(gradeS q))) := by ring
    have e2 : 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) / 2 ^ 163 =
        (191 / 10 / 2 ^ 163) * (√(shiftQ q) * gradeS q * √(√(gradeS q))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hw0
  linarith

/-! ## The superlinear term in closed form -/

set_option exponentiation.threshold 1100 in
/-- **The superlinear term**: `19.1 √(q + 2.85 · 2^60) · S · √√S ≤ 231 q √(q √q) + 2^125` for
every `q` (for `q ≥ 2^66`: `S ≤ 7q` and `q + 2.85 · 2^60 ≤ 1.0465 q`; below `2^66` the term is at
most `2^125`). -/
theorem superTerm_le (q : ℕ) :
    191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) ≤
      231 * q * √((q : ℝ) * √(q : ℝ)) + 2 ^ 125 := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hS0 := gradeS_nonneg q
  have hsh0 : 0 ≤ shiftQ q := by unfold shiftQ; positivity
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hss0 := Real.sqrt_nonneg (√(q : ℝ))
  have hqs0 := Real.sqrt_nonneg ((q : ℝ) * √(q : ℝ))
  rcases le_or_gt (2 ^ 66 : ℝ) q with h66 | h66
  · -- `q ≥ 2^66`
    have h1 : √(shiftQ q) ≤ 1023 / 1000 * √(q : ℝ) := by
      rw [show 1023 / 1000 * √(q : ℝ) = √((1023 / 1000) ^ 2 * q) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      unfold shiftQ
      linarith
    have h2 : gradeS q ≤ 7 * q := by unfold gradeS; linarith
    have h3 : √(√(gradeS q)) ≤ 1627 / 1000 * √(√(q : ℝ)) := by
      rw [show 1627 / 1000 * √(√(q : ℝ)) = √(√((1627 / 1000) ^ 4 * q)) by
        rw [show ((1627 / 1000 : ℝ) ^ 4 * q) = ((1627 / 1000) ^ 2) ^ 2 * q by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      nlinarith
    have h4 : √(q : ℝ) * √(√(q : ℝ)) = √((q : ℝ) * √(q : ℝ)) := by
      rw [Real.sqrt_mul hq0]
    have hA : 0 ≤ 1023 / 1000 * √(q : ℝ) := by positivity
    have hB : 0 ≤ 1627 / 1000 * √(√(q : ℝ)) := by positivity
    calc 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q))
        ≤ 191 / 10 * (1023 / 1000 * √(q : ℝ)) * (7 * q) * (1627 / 1000 * √(√(q : ℝ))) := by
          gcongr
      _ = 191 / 10 * (1023 / 1000) * 7 * (1627 / 1000) * q * (√(q : ℝ) * √(√(q : ℝ))) := by ring
      _ = 191 / 10 * (1023 / 1000) * 7 * (1627 / 1000) * q * √((q : ℝ) * √(q : ℝ)) := by
          rw [h4]
      _ ≤ 231 * q * √((q : ℝ) * √(q : ℝ)) + 2 ^ 125 := by
          have : 0 ≤ (q : ℝ) * √((q : ℝ) * √(q : ℝ)) := by positivity
          nlinarith
  · -- `q < 2^66`
    have h1 : √(shiftQ q) ≤ 103 / 100 * 2 ^ 33 := by
      refine sqrt_le_of_le_sq (by positivity) ?_
      unfold shiftQ
      nlinarith
    have h2 : gradeS q ≤ 7 * 2 ^ 66 := by unfold gradeS; linarith
    have h3 : √(√(gradeS q)) ≤ 2302 / 1000 * 2 ^ 16 := by
      refine sqrt_sqrt_le_of_le_pow (by positivity) ?_
      unfold gradeS
      nlinarith
    calc 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q))
        ≤ 191 / 10 * (103 / 100 * 2 ^ 33) * (7 * 2 ^ 66) * (2302 / 1000 * 2 ^ 16) := by
          gcongr
      _ ≤ 2 ^ 125 := by norm_num
      _ ≤ 231 * q * √((q : ℝ) * √(q : ℝ)) + 2 ^ 125 := by
          have : 0 ≤ (q : ℝ) * √((q : ℝ) * √(q : ℝ)) := by positivity
          nlinarith

set_option exponentiation.threshold 1100 in
/-- **The superlinear term for `q ≤ 2^64`**: at most `2^121`. -/
theorem superTerm_le_64 {q : ℕ} (hq : q ≤ 2 ^ 64) :
    191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q)) ≤ 2 ^ 121 := by
  have hq' : (q : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hS0 := gradeS_nonneg q
  have h1 : √(shiftQ q) ≤ 109 / 100 * 2 ^ 32 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    unfold shiftQ
    nlinarith
  have h2 : gradeS q ≤ 10 * 2 ^ 64 := by unfold gradeS; linarith
  have h3 : √(√(gradeS q)) ≤ 1779 / 1000 * 2 ^ 16 := by
    refine sqrt_sqrt_le_of_le_pow (by positivity) ?_
    unfold gradeS
    nlinarith
  calc 191 / 10 * √(shiftQ q) * gradeS q * √(√(gradeS q))
      ≤ 191 / 10 * (109 / 100 * 2 ^ 32) * (10 * 2 ^ 64) * (1779 / 1000 * 2 ^ 16) := by gcongr
    _ ≤ 2 ^ 121 := by norm_num

/-! ## The closed forms -/

set_option exponentiation.threshold 1100 in
/-- **The depth-aware leanSPHINCS QRPM bound with the superlinear term**: for `q ≤ 2^88` and
every `d`, with `d' = min d q`,
`sphincsQrpmDepthBound q d ≤ ((1566 √(q d') + 642 √q + 231 q √(q √q) / 2^99 + 57 · 2^30) / 2^64)²`
(`q √(q √q) = q^{7/4}`). -/
theorem sphincsQrpmDepthBound_le_super {q d : ℕ} (hq : q ≤ 2 ^ 88) :
    sphincsQrpmDepthBound q d ≤ ENNReal.ofReal (((1566 * √((q : ℝ) * (min d q : ℕ)) +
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
  refine sphincsQrpmDepthBound_le_of hq hK0 (clsBoundSD_rpow_le_cube hq) ?_
  linarith

set_option exponentiation.threshold 1100 in
/-- **The depth-aware leanSPHINCS QRPM bound for `q ≤ 2^64`**: for every `d`, with `d' = min d q`,
`sphincsQrpmDepthBound q d ≤ ((1566 √(q d') + 642 √q + 57 · 2^30) / 2^64)²`. -/
theorem sphincsQrpmDepthBound_le_64 {q d : ℕ} (hq : q ≤ 2 ^ 64) :
    sphincsQrpmDepthBound q d ≤ ENNReal.ofReal (((1566 * √((q : ℝ) * (min d q : ℕ)) +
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
  refine sphincsQrpmDepthBound_le_of hq88 hK0 (clsBoundSD_rpow_le_cube hq88) ?_
  linarith

end SphincsQuantumSecurity.Tight

end
