module

public import SphincsQuantumSecurity.Param.LeanParams
public import SphincsQuantumSecurity.Bound
public import Quantum.SufCma.GamePar
public import Quantum.Xmss.Keccak
public import Quantum.Sphincs.Coverage

@[expose] public section

/-!
# The bound over the parameters: hash output length, digest layout, lifetime

**The shape.** PR 760's depth-aware QRPM bound for leanSPHINCS, in amplitude (the square root of
the forging probability), is a sum of three kinds of terms:

* **hash-target terms**: every event whose target is one `n`-bit value (a chain value, a Merkle
  node, a root, a hidden `n`-bit block of a sponge input, a selected encoding digest) costs
  `2^-n` per cell, so its amplitude carries `2^(-n/2)`. These are the `h`-round event
  `4.899 √(q d')`, the hybrid `39 √(q d')`, the encoding term `641 √q` (with the capacity residual
  `q 2^-111` absorbed: `642`), and the floor `57 · 2^30` (the signer's and verifier's own reads,
  the randomizer collisions among the `N` signatures `N² 2^-n`, the mismatch terms);
* **the coverage term**: FORS coverage is a property of the digest layout, the lifetime and the
  FORS shape, not of `n`: a fresh digest is covered with probability `ρ · 2^-128` with
  `ρ = coverageRate p` (`Quantum.Sphincs.Coverage`'s mean price, in units of `2^-128`), and the
  direct QRPM route pays it on the first `H_msg` call, where the index bits held by the second call
  are not yet fixed: a union over their `2^lo` values (`loBits p`, the "Half event", `2^16` for
  leanSPHINCS). Its amplitude is `√(24 · 2^lo · ρ) · √(q d') · 2^-64`, with `24 = 6 · 2 · 2` (the
  event bound's `6`, two `h` sub-rounds per round, two `h` cells per call);
* **the capacity term** `231 q^{7/4} / 2^163` (`Tight.lean`): Keccak-f's capacity (`2^512`),
  independent of `n`.

`paramEval p q d` is this shape with the hash-target terms at `2^(-n/2)`, `n = 8 · p.digestBytes`,
and the coverage term at `p`'s layout, lifetime and FORS shape, every other constant at
leanSPHINCS's values. At `leanParams` it is at most `sphincsSuperShape.eval q d`, the proved
bound (`paramEval_leanParams_le`: `loBits leanParams = 16`, `coverageRate leanParams ≤ 1.4726` by
PR 760's kernel-checked certificate `coverCert`).

**The statement.** `ParamQrpmSecure p qMax`: every parallel quantum adversary against
`sufCmaScheme p` making `q ≤ qMax` permutation calls in `d` rounds and at most
`p.signatureLimit` signing requests forges with probability at most `paramEval p q d`.

**What is proved and what is not.** The theorems of `Proof.lean` prove the statement's leanSPHINCS
secure with the bound `sphincsSuperShape.eval`; `Instance.lean` shows `sufCmaScheme leanParams`
is that scheme up to the repackaging of its records, and `paramEval_leanParams_le` that the
parameterized bound at `leanParams` is the proved one. The general statement `Conjecture`
(`ParamQrpmSecure p (2^88)` for every `p` of the family `InFamily`: leanSPHINCS's WOTS+C code
density and counter, 16 to 32 digest bytes, a one- or two-call digest with all FORS leaves in the
first call, a lifetime at most leanSPHINCS's) is **not proved**: PR 760's proof is specific to the
statement's constants, and re-running it generically is out of scope. Where the family moves the
constants held fixed: `642` (through the codeword density `1/ρ_c` of `v = 4 · digestBytes` chains
at sum `2 v`) and the floor `57 · 2^30` (the signer's `3 · 2^32 · N` worst-case counter reads and
the `N² 2^-n` randomizer collisions, both at most leanSPHINCS's for the family) are expected to
move by small factors, not in their scaling; the conjecture is stated at leanSPHINCS's values and
should be read with that margin.
-/

open scoped ENNReal
open IPFunctor Quantum Quantum.SufCma Finset

namespace SphincsQuantumSecurity.Param

/-! ## The game at the parameters `p` -/

/-- The sponge state. -/
abbrev State : Type := Quantum.Xmss.X × Quantum.Xmss.Z

/-- A parallel quantum adversary against `sufCmaScheme p`. -/
abbrev Adversary (p : Params) : Type 1 :=
  AdversaryPar (PublicKey p) HashSig.Message (Option (Signature p)) (Forgery p) State

variable {p : Params}

/-- The forging probability. -/
noncomputable def winProb (A : Adversary p) : ℝ≥0∞ :=
  winProbPar (sufCmaScheme p) Quantum.Xmss.keccakStateEquiv A

/-- At most `q` permutation calls on every path. -/
def CallsAtMost (A : Adversary p) (q : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar widthCharge) q

/-- At most `d` rounds on every path. -/
def DepthAtMost (A : Adversary p) (d : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar roundCharge) d

/-- At most `s` signing requests on every path. -/
def SigningRequestsAtMost (A : Adversary p) (s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (A pk) (cmdChargePar signChargePar) s

/-! ## The coverage rate and the digest layout -/

/-- **The coverage rate** `ρ` of a key that has signed `N` uniformly indexed messages, in units of
`2^-128`: `2^128 · E_{m ~ Bin(N, 2^-h)} [(1 - (1 - 2^-a)^m)^k]`, the mean over the load `m` of one
FORS instance of the probability that a fresh digest at that instance selects `k` opened leaves
(`Quantum.Sphincs.Coverage`'s `expectedPrice`, over `ℝ`). -/
noncomputable def coverageRate (p : Params) : ℝ :=
  2 ^ 128 * ∑ m ∈ range (p.signatureLimit + 1),
    (p.signatureLimit.choose m : ℝ) * (1 / 2 ^ p.indexBits) ^ m *
      (1 - 1 / 2 ^ p.indexBits) ^ (p.signatureLimit - m) *
      (1 - (1 - 1 / 2 ^ p.forsTreeHeight) ^ m) ^ p.forsTreeCount

/-- At leanSPHINCS's parameters the rate is PR 760's `binomMean`, cast to `ℝ`. -/
theorem coverageRate_leanParams_eq :
    coverageRate leanParams = 2 ^ 128 *
      ((Quantum.Sphincs.binomMean Sphincs.signatureLimit (1 / 2 ^ 26) Quantum.Sphincs.coverProb :
        ℚ) : ℝ) := by
  unfold coverageRate Quantum.Sphincs.binomMean Quantum.Sphincs.coverProb
  push_cast
  rfl

/-- **`coverageRate leanParams ≤ 4.61 · 10^-6`** at this branch's lifetime `2^29`, the certificate
of `Coverage.lean`'s `coverCert`, checked by the kernel. -/
theorem coverageRate_leanParams_le_l29 : coverageRate leanParams ≤ 461 / 100000000 := by
  rw [coverageRate_leanParams_eq]
  have h := Quantum.Sphincs.expectedPrice_le
  rw [Quantum.Sphincs.expectedPrice_eq] at h
  have h' : ((Quantum.Sphincs.binomMean Sphincs.signatureLimit (1 / 2 ^ 26)
      Quantum.Sphincs.coverProb : ℚ) : ℝ) ≤ ((Quantum.Sphincs.rhoCov / 2 ^ 128 : ℚ) : ℝ) :=
    Rat.cast_le.mpr h
  unfold Quantum.Sphincs.rhoCov at h'
  push_cast at h'
  calc (2 : ℝ) ^ 128 * _ ≤ 2 ^ 128 * (461 / 100000000 / 2 ^ 128) := by gcongr
    _ = 461 / 100000000 := by norm_num

/-- The full-lifetime value `1.4726` still bounds the rate (the proved instance below is against
the full-lifetime shape). -/
theorem coverageRate_leanParams_le : coverageRate leanParams ≤ 1.4726 :=
  coverageRate_leanParams_le_l29.trans (by norm_num)

/-- The bits of big-endian byte `j` of a `bytes`-byte field that survive its cut to `bits` bits. -/
def byteBits (bits bytes j : ℕ) : ℕ := min 8 (bits - 8 * (bytes - 1 - j))

/-- **The index bits held by the second `H_msg` call** (the digest's bytes from position 32 on):
`0` for a one-call digest. The direct QRPM proof's coverage event is paid on the first call, with
a union over the `2^lo` values of these bits. -/
def loBits (p : Params) : ℕ :=
  if p.digestCallCount ≤ 1 then 0 else
    (∑ j ∈ range p.treeIndexByteCount,
      if 32 ≤ p.forsMessageByteCount + j then byteBits (p.lowerHeight + p.topHeight)
        p.treeIndexByteCount j else 0) +
    ∑ j ∈ range p.leafIndexByteCount,
      if 32 ≤ p.forsMessageByteCount + p.treeIndexByteCount + j then
        byteBits p.lowerHeight p.leafIndexByteCount j else 0

/-- leanSPHINCS: the second call holds the low byte of the tree index and the leaf, `16` bits. -/
theorem loBits_leanParams : loBits leanParams = 16 := by decide

/-! ## The bound -/

/-- **The parameterized bound**: for `q` calls in `d` rounds, `d' = min d q`, `n = 8 digestBytes`,
`ρ = coverageRate p`, `lo = loBits p`,

`((43.9 √(q d') + 642 √q + 57 · 2^30) / 2^(n/2) + √(24 · 2^lo · ρ) √(q d') / 2^64 +
231 q^{7/4} / 2^163)²`. -/
noncomputable def paramEval (p : Params) (q d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((439 / 10 * √((q : ℝ) * (min d q : ℕ)) + 642 * √(q : ℝ) + 57 * 2 ^ 30) /
      2 ^ (4 * p.digestBytes) +
    √(24 * 2 ^ loBits p * coverageRate p) * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 +
    231 * (q : ℝ) ^ (7 / 4 : ℝ) / 2 ^ 163) ^ 2)

/-- **The parameterized end statement**: every parallel quantum adversary against
`sufCmaScheme p` making at most `q ≤ qMax` permutation calls in at most `d` rounds and at most
`p.signatureLimit` signing requests forges with probability at most `paramEval p q d`. -/
def ParamQrpmSecure (p : Params) (qMax : ℕ) : Prop :=
  ∀ (q d : ℕ) (A : Adversary p), q ≤ qMax →
    CallsAtMost A q → DepthAtMost A d → SigningRequestsAtMost A p.signatureLimit →
      winProb A ≤ paramEval p q d

/-- **At leanSPHINCS's parameters the parameterized bound is the proved one**:
`paramEval leanParams q d ≤ sphincsSuperShape.eval q d`. -/
theorem paramEval_leanParams_le (q d : ℕ) :
    paramEval leanParams q d ≤ sphincsSuperShape.eval q d := by
  unfold paramEval SuperShape.eval sphincsSuperShape
  refine ENNReal.ofReal_le_ofReal ?_
  have hX := Real.sqrt_nonneg ((q : ℝ) * (min d q : ℕ))
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs := Real.sqrt_nonneg (q : ℝ)
  have hr := Real.rpow_nonneg hq0 (7 / 4 : ℝ)
  have hρ := coverageRate_leanParams_le
  have hρ0 : 0 ≤ 24 * 2 ^ loBits leanParams * coverageRate leanParams := by
    rw [loBits_leanParams]
    have : (0 : ℝ) ≤ coverageRate leanParams := by
      unfold coverageRate
      refine mul_nonneg (by positivity) (sum_nonneg fun m _ ↦ ?_)
      have h1 : (1 : ℝ) - 1 / 2 ^ leanParams.indexBits ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / 2 ^ leanParams.indexBits := by positivity
        linarith
      have h2 : (0 : ℝ) ≤ 1 - 1 / 2 ^ leanParams.indexBits := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ 1 - 1 / 2 ^ leanParams.forsTreeHeight := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) - 1 / 2 ^ leanParams.forsTreeHeight ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / 2 ^ leanParams.forsTreeHeight := by positivity
        linarith
      have h5 : (0 : ℝ) ≤ 1 - (1 - 1 / 2 ^ leanParams.forsTreeHeight) ^ m := by
        have := pow_le_one₀ h3 h4 (n := m)
        linarith
      positivity
    positivity
  have hcov : √(24 * 2 ^ loBits leanParams * coverageRate leanParams) ≤ 15221 / 10 := by
    rw [Real.sqrt_le_left (by norm_num), loBits_leanParams]
    calc 24 * (2 : ℝ) ^ 16 * coverageRate leanParams ≤ 24 * 2 ^ 16 * 1.4726 := by gcongr
      _ ≤ (15221 / 10) ^ 2 := by norm_num
  have hn : (2 : ℝ) ^ (4 * leanParams.digestBytes) = 2 ^ 64 := by
    unfold leanParams
    norm_num
  rw [hn]
  have h0 : 0 ≤ (439 / 10 * √((q : ℝ) * (min d q : ℕ)) + 642 * √(q : ℝ) + 57 * 2 ^ 30) / 2 ^ 64 +
      √(24 * 2 ^ loBits leanParams * coverageRate leanParams) * √((q : ℝ) * (min d q : ℕ)) /
        2 ^ 64 + 231 * (q : ℝ) ^ (7 / 4 : ℝ) / 2 ^ 163 := by positivity
  refine pow_le_pow_left₀ h0 ?_ 2
  have e : (1566 * √((q : ℝ) * (min d q : ℕ)) + 642 * √(q : ℝ) +
      231 * (q : ℝ) ^ (7 / 4 : ℝ) / 2 ^ 99 + 57 * 2 ^ 30) / 2 ^ 64 =
      (439 / 10 * √((q : ℝ) * (min d q : ℕ)) + 642 * √(q : ℝ) + 57 * 2 ^ 30) / 2 ^ 64 +
        15221 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 +
        231 * (q : ℝ) ^ (7 / 4 : ℝ) / 2 ^ 163 := by ring
  rw [e]
  have : √(24 * 2 ^ loBits leanParams * coverageRate leanParams) *
      √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 ≤
      15221 / 10 * √((q : ℝ) * (min d q : ℕ)) / 2 ^ 64 := by
    gcongr
  linarith

/-! ## The family and the conjecture -/

/-- **The family of parameter sets the conjecture ranges over**: leanSPHINCS's WOTS+C code density
(target sum `2 v`, `v = 4 · digestBytes` chains), counter and attempt limit; 16 to 32 digest bytes;
a digest of at most two calls whose first call holds every FORS leaf; a lifetime at most
leanSPHINCS's. -/
structure InFamily (p : Params) : Prop where
  /-- At least 128-bit digests. -/
  digestBytes_ge : 16 ≤ p.digestBytes
  /-- At most Keccak-256's output. -/
  digestBytes_le : p.digestBytes ≤ 32
  /-- The target sum is twice the number of chains, as leanSPHINCS's `128 = 2 · 64`. -/
  targetSum_eq : p.targetSum = 8 * p.digestBytes
  /-- 32-bit counters. -/
  counterBytes_eq : p.counterBytes = 4
  /-- `2^32` attempts. -/
  attempts_eq : p.encodingAttemptLimit = 2 ^ 32
  /-- A one- or two-call digest. -/
  calls_le : p.digestCallCount ≤ 2
  /-- The first call holds every FORS leaf. -/
  forsMessage_lt : p.forsMessageByteCount < 32
  /-- A lifetime at most leanSPHINCS's. -/
  limit_le : p.signatureLimit ≤ 1182000000

/-- leanSPHINCS is in the family. -/
theorem inFamily_leanParams : InFamily leanParams where
  digestBytes_ge := le_rfl
  digestBytes_le := by decide
  targetSum_eq := rfl
  counterBytes_eq := rfl
  attempts_eq := rfl
  calls_le := by decide
  forsMessage_lt := by decide
  limit_le := by decide

/-- **The conjecture**: the parameterized bound holds on the family, for `q ≤ 2^88`. Not proved;
its instance at `leanParams` is the proved theorem (`Proof.lean`, `paramEval_leanParams_le`) up to
the repackaging of `Instance.lean`. -/
def Conjecture : Prop := ∀ p : Params, InFamily p → ParamQrpmSecure p (2 ^ 88)

end SphincsQuantumSecurity.Param

end
