module

public import Statement.Keccak
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-!
# The Keccak state as rate and capacity

Copied from leanVM PR 760, `formal/quantum/Quantum/Xmss/Keccak.lean` (commit 0042b0f7), keeping
only what the quantum SUF-CMA game needs: the equivalence `keccakStateEquiv : KeccakState ≃ X × Z`
between the statement's Keccak state (25 lanes of 64 bits) and the sponge's rate `X` (1088 bits)
and capacity `Z` (512 bits), both vectors over `ZMod 2` so that XOR is addition. The quantum
random-permutation model (`Quantum.Model`) adds the oracle's answer into the response register, so
it needs the state to be an additive group; `X × Z` is the group the game runs on, and the
statement's `π` is transported through `keccakStateEquiv`.

* `keccakStateEquiv`: rate bit `j` is bit `j % 64` of lane `j / 64` (lanes `0` to `16`),
  capacity bit `j` is bit `j % 64` of lane `17 + j / 64`.
* `spongeView π`: a permutation of the Keccak state transported to `X × Z`.

The sponge lemmas of the original file (absorption, the hash as a sponge) are not needed for the
statement and are not copied.
-/

namespace Quantum.Xmss

open LeanVM.Semantics

/-- The rate of Keccak-256, 1088 bits, as a vector over `ZMod 2` (XOR is addition). -/
abbrev X : Type := Fin 1088 → ZMod 2

/-- The capacity of Keccak-256, 512 bits, as a vector over `ZMod 2`. -/
abbrev Z : Type := Fin 512 → ZMod 2
/-! ## Bits -/

/-- A bit as an element of `ZMod 2`. -/
def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitOf_xor (a b : Bool) : bitOf (a ^^ b) = bitOf a + bitOf b := by
  cases a <;> cases b <;> decide

@[simp]
theorem bitOf_eq_one_iff (b : Bool) : bitOf b = 1 ↔ b = true := by
  cases b <;> decide

@[simp]
theorem bitOf_false : bitOf false = 0 := rfl

@[simp]
theorem bitOf_true : bitOf true = 1 := rfl

theorem bitOf_injective : Function.Injective bitOf := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitOf_decide_eq_one (z : ZMod 2) : bitOf (decide (z = 1)) = z := by
  revert z
  decide

/-- The bit vector with the given `ZMod 2` digits, least significant first. -/
def ofBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (f i = 1))).cast List.length_ofFn

theorem getLsbD_ofBits {n : ℕ} (f : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    (ofBits f).getLsbD i = decide (f ⟨i, hi⟩ = 1) := by
  rw [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [hi]

/-- The bits of a bit vector as `ZMod 2` digits, least significant first. -/
def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun v i := bitOf (v.getLsbD i)
  invFun := ofBits
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_ofBits _ i hi]
    simp
  right_inv f := by
    funext i
    show bitOf ((ofBits f).getLsbD i) = f i
    rw [getLsbD_ofBits _ i i.isLt, bitOf_decide_eq_one]

theorem bitsEquiv_apply (n : ℕ) (v : BitVec n) (i : Fin n) : bitsEquiv n v i = bitOf (v.getLsbD i) :=
  rfl

theorem getLsbD_bitsEquiv_symm (n : ℕ) (f : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    ((bitsEquiv n).symm f).getLsbD i = decide (f ⟨i, hi⟩ = 1) :=
  getLsbD_ofBits f i hi

/-- A lane's 64 bits, least significant first. -/
def laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans
    (bitsEquiv 64)

theorem laneEquiv_apply (w : UInt64) (b : Fin 64) : laneEquiv w b = bitOf (w.toBitVec.getLsbD b) :=
  rfl

theorem laneEquiv_xor (a b : UInt64) : laneEquiv (a ^^^ b) = laneEquiv a + laneEquiv b := by
  funext i
  simp only [laneEquiv_apply, UInt64.toBitVec_xor, BitVec.getLsbD_xor, bitOf_xor, Pi.add_apply]

theorem laneEquiv_zero : laneEquiv 0 = 0 := by
  funext i
  simp [laneEquiv_apply]

/-! ## The state as rate and capacity -/

theorem lane_eq_getElem (s : KeccakState) (i : ℕ) (h : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, h]

theorem lane_ofFn (g : Fin 25 → UInt64) (i : ℕ) (h : i < 25) :
    Keccak.lane (Vector.ofFn g) i = g ⟨i, h⟩ := by
  simp [Keccak.lane, h]

/-- **The Keccak state as rate and capacity.** Rate bit `j` is bit `j % 64` of lane `j / 64`, capacity
bit `j` is bit `j % 64` of lane `17 + j / 64`. -/
def keccakStateEquiv : KeccakState ≃ X × Z where
  toFun s := (fun j ↦ laneEquiv (Keccak.lane s (j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩,
    fun j ↦ laneEquiv (Keccak.lane s (17 + j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩)
  invFun p := Vector.ofFn fun i ↦ laneEquiv.symm fun b ↦
    if h : i.val < 17 then p.1 ⟨64 * i + b, by omega⟩ else p.2 ⟨64 * (i - 17) + b, by omega⟩
  left_inv s := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_eq, ← lane_eq_getElem s i hi]
    funext b
    split_ifs with h
    · simp only [show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega]
    · simp only [show 17 + (64 * (i - 17) + b) / 64 = i by omega,
        show (64 * (i - 17) + b) % 64 = b by omega]
  right_inv p := by
    obtain ⟨x, z⟩ := p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · congr 1
        ext
        simp only
        omega
      · exfalso
        simp only [not_lt] at h
        omega
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · exfalso
        simp only at h
        omega
      · congr 1
        ext
        simp only
        omega

theorem keccakStateEquiv_fst (s : KeccakState) (j : Fin 1088) :
    (keccakStateEquiv s).1 j =
      bitOf ((Keccak.lane s (j / 64)).toBitVec.getLsbD (j % 64)) :=
  rfl

theorem keccakStateEquiv_zero : keccakStateEquiv (Vector.replicate 25 0) = (0, 0) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show 17 + (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]

/-- A permutation of the Keccak state, transported to `X × Z`. -/
def spongeView (π : Equiv.Perm KeccakState) : Equiv.Perm (X × Z) :=
  keccakStateEquiv.permCongr π

end Quantum.Xmss

end
