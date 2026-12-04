module

public import SphincsQuantumSecurity.Bound
public import Quantum.Qrom.Sphincs.DepthSecurity
public import Quantum.Qrom.Sphincs.Multi.BoundValue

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
* `MultiUserQromSecure n total qMax bound`: an adversary against `n` users making at most
  `q ≤ qMax` calls of `H`, at most `signatureLimit` requests to each user and `total` overall,
  forges for some user with probability at most `bound q` (sequential calls: PR 760 has no
  depth-aware multi-user theorem). `LeanSphincsMultiUserQromSecurity ρ n total` for
  `n, total ≤ 2^64`, `q ≤ 2^64`, with `ρ` any certified bound on the worst user's coverage rate
  (`MuShape.eval`): `0.51 n² / 2^128 + (((√6 √(1 + ρ) + 2) q + 257.3 √q + 909 √(1 + ρ) + 30) / 2^64)²`.
  The certified rates at the lifetime `2^29` of this branch (`rhoMaxR_two_pow_*`): `0.00681` at
  `n ≤ 2^10`, `0.01358` at `2^20`, `0.02176` at `2^32`, `0.03542` at `2^40`, `0.149` at `2^48`,
  `0.6003` at `2^56`, `2.135` at `2^64`; one user `0.00000461`.
-/

open scoped ENNReal
open IPFunctor

namespace SphincsQuantumSecurity.Qrom

open Quantum.Qrom.Sphincs (sphincsRom)
open Quantum.Qrom.Sphincs.Multi (sphincsValid rhoMaxQ rhoMaxR sphincsQromMuBound)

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

/-! ## Many users -/

/-- A multi-user QROM adversary against `n` leanSPHINCS users. -/
abbrev MuAdversary (n : ℕ) :=
  Quantum.Qrom.SufCma.Multi.MuAdversary n Sphincs.PublicKey HashSig.Message
    (Option Sphincs.Signature) Sphincs.Forgery

/-- The winning probability of the `n`-user QROM game: the adversary forges for some user. -/
noncomputable def muWinProb {n : ℕ} (A : MuAdversary n) : ℝ≥0∞ :=
  Quantum.Qrom.SufCma.Multi.muWinProb sphincsRom sphincsValid n A

/-- At most `q` calls of `H` on every path. -/
def MuHashCallsAtMost {n : ℕ} (A : MuAdversary n) (q : ℕ) : Prop :=
  ∀ pks, IFreeM.IsChargeBound (A pks)
    (Quantum.Qrom.SufCma.Multi.cmdCharge Quantum.Qrom.SufCma.Multi.hashCharge) q

/-- At most `s` signing requests to each user on every path. -/
def PerUserRequestsAtMost {n : ℕ} (A : MuAdversary n) (s : ℕ) : Prop :=
  ∀ pks i, IFreeM.IsChargeBound (A pks)
    (Quantum.Qrom.SufCma.Multi.cmdCharge (Quantum.Qrom.SufCma.Multi.signChargeAt i)) s

/-- At most `t` signing requests overall on every path. -/
def TotalRequestsAtMost {n : ℕ} (A : MuAdversary n) (t : ℕ) : Prop :=
  ∀ pks, IFreeM.IsChargeBound (A pks)
    (Quantum.Qrom.SufCma.Multi.cmdCharge Quantum.Qrom.SufCma.Multi.signCharge) t

/-- **leanSPHINCS is multi-user quantum SUF-CMA secure in the QROM with the bound `bound` up to
`qMax` calls**: every adversary against `n` users making at most `q ≤ qMax` calls of `H`, at
most `signatureLimit` signing requests to each user and at most `total` overall forges for some
user with probability at most `bound q`. -/
def MultiUserQromSecure (n total qMax : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (A : MuAdversary n), q ≤ qMax → MuHashCallsAtMost A q →
    PerUserRequestsAtMost A Sphincs.signatureLimit → TotalRequestsAtMost A total →
      muWinProb A ≤ bound q

/-- **The multi-user bound in closed form** at the worst user's certified coverage rate `ρ`
(in units of `2^-128`):
`0.51 n² / 2^128 + (((√6 √(1 + ρ) + 2) q + 257.3 √q + 909 √(1 + ρ) + 30) / 2^64)²`. -/
noncomputable def muEval (ρ : ℝ) (n q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (0.51 * (n : ℝ) ^ 2 / 2 ^ 128 +
    (((√6 * √(1 + ρ) + 2) * q + 257.3 * √(q : ℝ) + 909 * √(1 + ρ) + 30) / 2 ^ 64) ^ 2)

/-- **The multi-user QROM end statement at the rate `ρ`**: for `n, total ≤ 2^64` users and
requests, `q ≤ 2^64` calls of `H`, with `ρ ≥ 0` a bound on the averaged worst user's coverage
rate `rhoMaxQ n ≤ ρ / 2^128`. -/
abbrev LeanSphincsMultiUserQromSecurity (ρ : ℝ) (n total : ℕ) : Prop :=
  MultiUserQromSecure n total (2 ^ 64) (muEval ρ n)

/-- **leanSPHINCS against many users in the QROM**, from PR 760's `leanSphincs_qrom_mu_security`
and `sphincsQromMuBound_le`. -/
theorem leanSphincsMultiUserQromSecurity {ρ : ℝ} {n total : ℕ} (hn : n ≤ 2 ^ 64)
    (ht : total ≤ 2 ^ 64) (hρ0 : 0 ≤ ρ) (hρ : rhoMaxQ n ≤ ENNReal.ofReal (ρ / 2 ^ 128)) :
    LeanSphincsMultiUserQromSecurity ρ n total :=
  fun q A hq hh hu hs ↦ by
    unfold muWinProb muEval
    exact (Quantum.Qrom.Sphincs.Multi.leanSphincs_qrom_mu_security n total q A hh hu hs).trans
      (Quantum.Qrom.Sphincs.Multi.sphincsQromMuBound_le hn ht hq hρ0 hρ)

/-- The worst user's rate from the certified grid: `n ≤ N` users and `rhoMaxR N ≤ r`. -/
theorem leanSphincsMultiUserQromSecurity_of_le {N : ℕ} {r : ℝ} {n total : ℕ} (hn : n ≤ N)
    (hN : N ≤ 2 ^ 64) (ht : total ≤ 2 ^ 64) (hr0 : 0 ≤ r) (hr : rhoMaxR N ≤ r) :
    LeanSphincsMultiUserQromSecurity r n total :=
  leanSphincsMultiUserQromSecurity (hn.trans hN) ht hr0
    (Quantum.Qrom.Sphincs.Multi.rhoMaxQ_le_of_le hn hr)

/-- **One user**: rate `0.00000461` (`rhoCov` at the lifetime `2^29`). -/
theorem leanSphincsMultiUserQromSecurity_one {total : ℕ} (ht : total ≤ 2 ^ 64) :
    LeanSphincsMultiUserQromSecurity 0.00000461 1 total :=
  leanSphincsMultiUserQromSecurity (by norm_num) ht (by norm_num)
    (Quantum.Qrom.Sphincs.Multi.rhoMaxQ_one.trans (ENNReal.ofReal_le_ofReal (by
      unfold Quantum.Sphincs.rhoCov; norm_num)))

/-- **At most `2^10` users**: rate `0.00681`. -/
theorem leanSphincsMultiUserQromSecurity_two_pow_10 {n total : ℕ} (hn : n ≤ 2 ^ 10)
    (ht : total ≤ 2 ^ 64) : LeanSphincsMultiUserQromSecurity 0.00681 n total :=
  leanSphincsMultiUserQromSecurity_of_le hn (by norm_num) ht (by norm_num)
    Quantum.Qrom.Sphincs.Multi.rhoMaxR_two_pow_10

/-- **At most `2^20` users**: rate `0.01358`. -/
theorem leanSphincsMultiUserQromSecurity_two_pow_20 {n total : ℕ} (hn : n ≤ 2 ^ 20)
    (ht : total ≤ 2 ^ 64) : LeanSphincsMultiUserQromSecurity 0.01358 n total :=
  leanSphincsMultiUserQromSecurity_of_le hn (by norm_num) ht (by norm_num)
    Quantum.Qrom.Sphincs.Multi.rhoMaxR_two_pow_20

/-- **At most `2^32` users**: rate `0.02176`. -/
theorem leanSphincsMultiUserQromSecurity_two_pow_32 {n total : ℕ} (hn : n ≤ 2 ^ 32)
    (ht : total ≤ 2 ^ 64) : LeanSphincsMultiUserQromSecurity 0.02176 n total :=
  leanSphincsMultiUserQromSecurity_of_le hn (by norm_num) ht (by norm_num)
    Quantum.Qrom.Sphincs.Multi.rhoMaxR_two_pow_32

/-- **At most `2^40` users**: rate `0.03542`. -/
theorem leanSphincsMultiUserQromSecurity_two_pow_40 {n total : ℕ} (hn : n ≤ 2 ^ 40)
    (ht : total ≤ 2 ^ 64) : LeanSphincsMultiUserQromSecurity 0.03542 n total :=
  leanSphincsMultiUserQromSecurity_of_le hn (by norm_num) ht (by norm_num)
    Quantum.Qrom.Sphincs.Multi.rhoMaxR_two_pow_40

/-- **At most `2^64` users**: rate `2.135`. -/
theorem leanSphincsMultiUserQromSecurity_two_pow_64 {n total : ℕ} (hn : n ≤ 2 ^ 64)
    (ht : total ≤ 2 ^ 64) : LeanSphincsMultiUserQromSecurity 2.135 n total :=
  leanSphincsMultiUserQromSecurity_of_le hn (by norm_num) ht (by norm_num)
    Quantum.Qrom.Sphincs.Multi.rhoMaxR_two_pow_64

end SphincsQuantumSecurity.Qrom

end
