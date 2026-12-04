module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# The shape of the bound

The forging probability is bounded by a square of a sum of four terms in the number of calls `q`
and the depth `d`, each divided by `2^64`:

`((a · √(q · min(d, q)) + b · q + c · √q + e) / 2^64)²`

* `a · √(q · min(d, q))`: the term that sees parallelism. A sequential adversary (`d = q`) pays
  `a · q`, Grover's `q²/2^128` scaling; `P` processors for `d` rounds (`q = P · d`) pay
  `a · d · √P`, so the square is `a² · d² · P / 2^128`: parallelism helps only as `√P`.
* `b · q`: linear in the calls, depth-insensitive (classical bookkeeping of the proof: recorded
  cells, the capacity rate).
* `c · √q`: the hybrid and read terms of the proof.
* `e`: the floor, charged on the honest signer's own hashing.

`BoundShape.eval` is the bound in `(q, d)`; `BoundShape.evalPD` the same shape in processors
`P` and depth `D`, and `eval_le_evalPD` says an adversary of `q ≤ P · D` calls in `d ≤ D` rounds
is covered by it. `sphincsBoundShape` holds the constants leanVM PR 760 proves for leanSPHINCS
(`Quantum.Sphincs.Assembly.sphincsQrpmDepthBound_le`, for `q ≤ 2^88`).
-/

open scoped ENNReal

namespace SphincsQuantumSecurity

/-- The four coefficients of the bound `((a √(q · min(d, q)) + b q + c √q + e) / 2^64)²`. -/
structure BoundShape where
  /-- `a`: the coefficient of `√(q · min(d, q))`, the parallelism-sensitive term. -/
  depth : ℝ
  /-- `b`: the coefficient of `q`. -/
  linear : ℝ
  /-- `c`: the coefficient of `√q`. -/
  sqrt : ℝ
  /-- `e`: the constant term. -/
  const : ℝ
  depth_nonneg : 0 ≤ depth
  linear_nonneg : 0 ≤ linear
  sqrt_nonneg : 0 ≤ sqrt
  const_nonneg : 0 ≤ const

namespace BoundShape

/-- **The bound at `q` calls in `d` rounds**:
`((a √(q · min(d, q)) + b q + c √q + e) / 2^64)²`. -/
noncomputable def eval (sh : BoundShape) (q d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((sh.depth * √((q : ℝ) * (min d q : ℕ)) + sh.linear * q +
    sh.sqrt * √(q : ℝ) + sh.const) / 2 ^ 64) ^ 2)

/-- **The bound at `P` processors for `D` rounds**:
`((a · D · √P + b · P · D + c · √(P · D) + e) / 2^64)²`. -/
noncomputable def evalPD (sh : BoundShape) (P D : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((sh.depth * (D * √(P : ℝ)) + sh.linear * (P * D) +
    sh.sqrt * √((P : ℝ) * D) + sh.const) / 2 ^ 64) ^ 2)

/-- At most `P · D` calls in at most `D` rounds: the `(q, d)` bound is below the `(P, D)` one. -/
theorem eval_le_evalPD (sh : BoundShape) {q d P D : ℕ} (hq : q ≤ P * D) (hd : d ≤ D) :
    sh.eval q d ≤ sh.evalPD P D := by
  have ha := sh.depth_nonneg
  have hb := sh.linear_nonneg
  have hc := sh.sqrt_nonneg
  have he := sh.const_nonneg
  have hq' : (q : ℝ) ≤ P * D := by exact_mod_cast hq
  have hmin : ((min d q : ℕ) : ℝ) ≤ D := by exact_mod_cast (min_le_left d q).trans hd
  have h1 : √((q : ℝ) * (min d q : ℕ)) ≤ D * √(P : ℝ) := by
    rw [show (D : ℝ) * √(P : ℝ) = √(((D : ℝ) ^ 2) * P) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    refine Real.sqrt_le_sqrt ?_
    calc (q : ℝ) * (min d q : ℕ) ≤ (P * D) * D :=
          mul_le_mul hq' hmin (by positivity) (by positivity)
      _ = (D : ℝ) ^ 2 * P := by ring
  have h2 : √(q : ℝ) ≤ √((P : ℝ) * D) := Real.sqrt_le_sqrt hq'
  unfold eval evalPD
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ sh.depth * √((q : ℝ) * (min d q : ℕ)) + sh.linear * q + sh.sqrt * √(q : ℝ) +
      sh.const := by positivity
  gcongr

end BoundShape

/-- **The constants leanVM PR 760 proves for leanSPHINCS** (commit 0042b0f7,
`Quantum.Sphincs.Assembly.sphincsQrpmDepthBound_le`): `a = 1566`, `b = 2^-25`, `c = 641`,
`e = 57 · 2^30`, for `q ≤ 2^88`. Of `a`, `4.9` is the `h`-round term, `1522` the FORS coverage
event paid on half-cells (the direct QRPM route's `2^16` loss), and `39` the hiding hybrid. -/
noncomputable def sphincsBoundShape : BoundShape where
  depth := 1566
  linear := 1 / 2 ^ 25
  sqrt := 641
  const := 57 * 2 ^ 30
  depth_nonneg := by norm_num
  linear_nonneg := by norm_num
  sqrt_nonneg := by norm_num
  const_nonneg := by norm_num

/-- The range of `q` for which PR 760's closed form holds. -/
def sphincsCallRange : ℕ := 2 ^ 88

end SphincsQuantumSecurity

end
