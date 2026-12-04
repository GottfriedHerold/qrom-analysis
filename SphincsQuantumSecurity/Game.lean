module

public import Quantum.SufCma.GamePar
public import Quantum.Xmss.Keccak
public import Statement.LeanSphincs

@[expose] public section

/-!
# leanSPHINCS against a parallel quantum adversary in the random-permutation model

The game is leanVM's (PR 760, `Quantum.SufCma.GamePar`), instantiated at the statement's
leanSPHINCS:

* **The model.** Keccak-f[1600] is a permutation `φ` of the sponge state `X × Z` (1088 rate bits,
  512 capacity bits, XOR groups; the statement's `KeccakState` through `keccakStateEquiv`), drawn
  uniformly once. The adversary calls `φ` and `φ⁻¹` on superpositions; the challenger (key
  generation, the signer, the verifier) makes classical basis calls of the same `φ`.
* **Parallelism.** The adversary's permutation calls come in *rounds*: one call of the port
  `.permPar w dir` applies `w` oracle unitaries at once, on `w` disjoint query registers, slot
  `i` calling `φ` or `φ⁻¹` as `dir i` says. Between rounds the adversary may apply any local
  operation (unitaries, measurements, classical control). A round's semantics is the product
  unitary (`Quantum.SufCma.run₂_challenged_permRound`).
* **Signing requests** are classical, one port `.sign m` per message `m`, answered by the
  statement's deterministic signer.
* **Winning**: strong unforgeability. The forgery `(m, σ)` verifies under the statement's
  verifier and the signer never returned `σ` for `m` (`Sphincs.SignerReturnedForgery`), with at
  most `signatureLimit` requests in the transcript.

The budgets are worst-case over every computation path (`IsChargeBound`, `IsRollBound`):

* `CallsAtMost A q`: the widths of the rounds add up to at most `q` (the total number of
  permutation calls, forward and inverse together);
* `DepthAtMost A d`: at most `d` rounds (the query depth);
* `WidthAtMost A P`: every round has width at most `P` (the number of parallel processors);
* `SigningRequestsAtMost A s`: at most `s` signing requests.

`callsAtMost_of_width`: `P` processors for `d` rounds make at most `P · d` calls.
-/

open scoped ENNReal
open IPFunctor Quantum Quantum.SufCma

namespace SphincsQuantumSecurity

/-- The sponge state the permutation acts on: Keccak's 1088 rate bits and 512 capacity bits. -/
abbrev State : Type := Quantum.Xmss.X × Quantum.Xmss.Z

/-- leanSPHINCS over `π`, as the statement's generic scheme
(`Sphincs.RandomPermutationModel.sufCmaScheme`): `SK.seed` sampling, key generation, the
deterministic signer, the verifier and the strong winning condition. -/
noncomputable abbrev scheme := Sphincs.RandomPermutationModel.sufCmaScheme

/-- **A parallel quantum adversary against leanSPHINCS**: from the public key, a quantum program
over rounds of permutation calls and classical signing requests, returning a claimed forgery. -/
abbrev Adversary : Type 1 :=
  AdversaryPar Sphincs.PublicKey HashSig.Message (Option Sphincs.Signature) Sphincs.Forgery State

/-- **The forging probability** of the adversary `A`: the probability that the quantum SUF-CMA game
returns `true`, averaged over the secret seed and the uniform permutation `φ`. -/
noncomputable def winProb (A : Adversary) : ℝ≥0∞ :=
  winProbPar scheme Quantum.Xmss.keccakStateEquiv A

/-! ## Budgets -/

/-- At most `q` permutation calls on every path: the widths of the rounds add up to at most
`q`. -/
def CallsAtMost (A : Adversary) (q : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar widthCharge) q

/-- At most `d` rounds of permutation calls on every path: the query depth. -/
def DepthAtMost (A : Adversary) (d : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar roundCharge) d

/-- Every round has width at most `P`: the number of parallel processors. (A roll bound whose
budget `P` never decreases.) -/
def WidthAtMost (A : Adversary) (P : ℕ) : Prop :=
  ∀ pk, IFreeM.IsRollBound (A pk) P (fun s c b ↦ cmdChargePar widthCharge s c ≤ b)
    (fun _ _ b ↦ b)

/-- At most `s` signing requests on every path. -/
def SigningRequestsAtMost (A : Adversary) (s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar signChargePar) s

/-! ## Processors times depth bounds the calls -/

section Width

universe u v

variable {Req Resp S : Type} [Fintype S] [DecidableEq S] {L : LocalSig.{u, v}}
  {X : QReg → Type} {A : QReg}

/-- A program whose rounds all have width at most `P` and that makes at most `D` rounds makes at
most `P * D` permutation calls. -/
theorem isChargeBound_width_of_isRollBound
    {x : IFreeM (QuantumComp.toIPFunctor L (advSpecPar Req Resp S)) X A} {P D : ℕ}
    (hP : IFreeM.IsRollBound x P (fun s c b ↦ cmdChargePar widthCharge s c ≤ b) (fun _ _ b ↦ b))
    (hD : IFreeM.IsChargeBound x (cmdChargePar roundCharge) D) :
    IFreeM.IsChargeBound x (cmdChargePar widthCharge) (P * D) := by
  induction x using IFreeM.inductionOn generalizing D with
  | pure _ _ => trivial
  | liftBind s c next ih =>
    obtain ⟨hw, hP'⟩ := (IFreeM.isRollBound_liftBind_iff c next P).mp hP
    obtain ⟨hr, hD'⟩ := (IFreeM.isChargeBound_liftBind_iff c next D).mp hD
    refine (IFreeM.isChargeBound_liftBind_iff c next (P * D)).mpr ?_
    rcases c with o | ⟨⟨w, dir⟩ | r, E, ℓ⟩
    · exact ⟨Nat.zero_le _, fun y ↦ ih y (hP' y) (hD' y)⟩
    · change w ≤ P at hw
      change 1 ≤ D at hr
      refine ⟨hw.trans (Nat.le_mul_of_pos_right P hr), fun y ↦ (ih y (hP' y) (hD' y)).mono ?_⟩
      change P * (D - 1) ≤ P * D - w
      rw [Nat.mul_sub_one]
      exact Nat.sub_le_sub_left hw _
    · exact ⟨Nat.zero_le _, fun y ↦ ih y (hP' y) (hD' y)⟩

end Width

/-- **`P` processors for `d` rounds make at most `P * d` calls.** -/
theorem callsAtMost_of_width {A : Adversary} {P d : ℕ} (hP : WidthAtMost A P)
    (hd : DepthAtMost A d) : CallsAtMost A (P * d) :=
  fun pk ↦ isChargeBound_width_of_isRollBound (hP pk) (hd pk)

end SphincsQuantumSecurity

end
