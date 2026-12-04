import Quantum.Sphincs.Assembly.Depth.BoundValue

/-! The end statement of `~/Projects/QROM/SphincsQuantumSecurity`, restated verbatim over PR 760's
modules (its `Quantum.SufCma.GamePar`, `Quantum.Xmss.Keccak`, `Statement.LeanSphincs` are the
files copied there), and proved from PR 760's `leanSphincs_qrpm_depth_security` and
`sphincsQrpmDepthBound_le`. A sanity check of the statement's shape, not part of either project. -/

open scoped ENNReal
open IPFunctor Quantum Quantum.SufCma Quantum.Sphincs.Assembly

namespace Check

abbrev State : Type := Quantum.Xmss.X × Quantum.Xmss.Z
noncomputable abbrev scheme := Sphincs.RandomPermutationModel.sufCmaScheme
abbrev Adversary : Type 1 :=
  AdversaryPar Sphincs.PublicKey HashSig.Message (Option Sphincs.Signature) Sphincs.Forgery State
noncomputable def winProb (A : Adversary) : ℝ≥0∞ :=
  winProbPar scheme Quantum.Xmss.keccakStateEquiv A
def CallsAtMost (A : Adversary) (q : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar widthCharge) q
def DepthAtMost (A : Adversary) (d : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar roundCharge) d
def SigningRequestsAtMost (A : Adversary) (s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar signChargePar) s

structure BoundShape where
  depth : ℝ
  linear : ℝ
  sqrt : ℝ
  const : ℝ
  depth_nonneg : 0 ≤ depth
  linear_nonneg : 0 ≤ linear
  sqrt_nonneg : 0 ≤ sqrt
  const_nonneg : 0 ≤ const

noncomputable def BoundShape.eval (sh : BoundShape) (q d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((sh.depth * √((q : ℝ) * (min d q : ℕ)) + sh.linear * q +
    sh.sqrt * √(q : ℝ) + sh.const) / 2 ^ 64) ^ 2)

def ParallelQrpmSecure (sh : BoundShape) (qMax : ℕ) : Prop :=
  ∀ (q d : ℕ) (A : Adversary), q ≤ qMax →
    CallsAtMost A q → DepthAtMost A d → SigningRequestsAtMost A Sphincs.signatureLimit →
      winProb A ≤ sh.eval q d

noncomputable def sphincsBoundShape : BoundShape where
  depth := 1566
  linear := 1 / 2 ^ 25
  sqrt := 641
  const := 57 * 2 ^ 30
  depth_nonneg := by norm_num
  linear_nonneg := by norm_num
  sqrt_nonneg := by norm_num
  const_nonneg := by norm_num

theorem leanSphincsParallelQrpmSecurity : ParallelQrpmSecure sphincsBoundShape (2 ^ 88) :=
  fun q d A hq hc hd hs ↦
    (leanSphincs_qrpm_depth_security q d A hc hd hs).trans <|
      (sphincsQrpmDepthBound_le hq).trans <| le_of_eq <| by
        unfold BoundShape.eval sphincsBoundShape
        congr 1
        ring

end Check

#print axioms Check.leanSphincsParallelQrpmSecurity
