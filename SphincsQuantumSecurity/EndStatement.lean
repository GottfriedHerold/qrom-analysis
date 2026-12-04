module

public import SphincsQuantumSecurity.Game
public import SphincsQuantumSecurity.Bound

@[expose] public section

/-!
# The end statement

`ParallelQrpmSecure sh qMax`: every parallel quantum adversary against leanSPHINCS in the quantum
random-permutation model that makes at most `q ≤ qMax` permutation calls in at most `d` rounds,
and at most `signatureLimit` signing requests, forges with probability at most

`((a · √(q · min(d, q)) + b · q + c · √q + e) / 2^64)²`

with `(a, b, c, e) = sh`. Honest hashing (key generation, the signer's answers, the forgery's
verification) is not charged to `q` or `d`.

* `ParallelQrpmSecure.processors`: the same in processors and depth: `P` processors for `D`
  rounds forge with probability at most `((a · D · √P + b · P · D + c · √(P · D) + e) / 2^64)²`.
* `ParallelQrpmSecure.of_quantumStronglyUnforgeablePar`: the bridge to leanVM's theorem shape
  (`Quantum.SufCma.QuantumStronglyUnforgeablePar`): a bound function below the shape on the range
  gives the statement.
* `LeanSphincsParallelQrpmSecurity`: the statement at the constants PR 760 proves
  (`sphincsBoundShape`, `q ≤ 2^88`), the one field of `Theorems`.
-/

open scoped ENNReal
open Quantum.SufCma

namespace SphincsQuantumSecurity

/-- **leanSPHINCS is quantum SUF-CMA secure in the QRPM against parallel adversaries with the
bound shape `sh` up to `qMax` calls**: every parallel quantum adversary making at most `q ≤ qMax`
permutation calls in at most `d` rounds and at most `signatureLimit` signing requests forges
with probability at most `sh.eval q d`. -/
def ParallelQrpmSecure (sh : BoundShape) (qMax : ℕ) : Prop :=
  ∀ (q d : ℕ) (A : Adversary), q ≤ qMax →
    CallsAtMost A q → DepthAtMost A d → SigningRequestsAtMost A Sphincs.signatureLimit →
      winProb A ≤ sh.eval q d

/-- **In processors and depth**: `P` processors for at most `D` rounds, `P · D ≤ qMax`, forge
with probability at most `sh.evalPD P D`. -/
theorem ParallelQrpmSecure.processors {sh : BoundShape} {qMax : ℕ}
    (h : ParallelQrpmSecure sh qMax) {P D : ℕ} (A : Adversary) (hPD : P * D ≤ qMax)
    (hP : WidthAtMost A P) (hD : DepthAtMost A D)
    (hs : SigningRequestsAtMost A Sphincs.signatureLimit) :
    winProb A ≤ sh.evalPD P D :=
  (h (P * D) D A hPD (callsAtMost_of_width hP hD) hD hs).trans
    (sh.eval_le_evalPD le_rfl le_rfl)

/-- **From leanVM's theorem shape.** A `QuantumStronglyUnforgeablePar` theorem for the statement's
leanSPHINCS over `keccakStateEquiv`, with a bound below `sh.eval` on `q ≤ qMax`, gives the
statement. leanVM PR 760's `Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security` with its
closed form `sphincsQrpmDepthBound_le` are two such facts for `sphincsBoundShape` and
`sphincsCallRange`. -/
theorem ParallelQrpmSecure.of_quantumStronglyUnforgeablePar {sh : BoundShape} {qMax : ℕ}
    {bound : ℕ → ℕ → ℝ≥0∞}
    (h : QuantumStronglyUnforgeablePar scheme Quantum.Xmss.keccakStateEquiv
      Sphincs.signatureLimit bound)
    (hbound : ∀ q d, q ≤ qMax → bound q d ≤ sh.eval q d) :
    ParallelQrpmSecure sh qMax :=
  fun q d A hq hc hd hs ↦ (h q d A hc hd hs).trans (hbound q d hq)

/-- **The end statement**: leanSPHINCS against parallel quantum adversaries in the random-permutation
model, with the constants of leanVM PR 760. An adversary making `q ≤ 2^88` calls of Keccak-f or
its inverse, in `d` rounds of parallel calls, and at most `1,182,000,000` signing requests, forges
with probability at most

`((1566 · √(q · min(d, q)) + q / 2^25 + 641 · √q + 57 · 2^30) / 2^64)²`. -/
abbrev LeanSphincsParallelQrpmSecurity : Prop :=
  ParallelQrpmSecure sphincsBoundShape sphincsCallRange

/-- The theorems this project is to deliver. A proof is a term of this structure; none is
supplied here. -/
structure Theorems where
  /-- leanSPHINCS against parallel quantum adversaries in the QRPM. -/
  leanSphincsParallelQrpmSecurity : LeanSphincsParallelQrpmSecurity

end SphincsQuantumSecurity

end
