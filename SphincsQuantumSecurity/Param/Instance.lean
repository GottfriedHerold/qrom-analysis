module

public import SphincsQuantumSecurity.Param.LeanParams

/-!
# leanSPHINCS is the parameterized scheme at `leanParams`

`leanParams`: 16-byte digests, target sum 128, 4-byte counters, `2^32` attempts, layer heights
`8, 8, 10`, FORS `24 × 10`, limit `1,182,000,000`. At these parameters every definition of
`Param/Scheme.lean` is definitionally the statement's (`Statement/LeanSphincs.lean`), up to the
repackaging of the key, opening, signature and forgery records (`toPublicKey`, `toSignature`,
`toForgery`: the same fields in the same order; the generic records are new structures, so they
are not the statement's types). The checks below are `rfl`: Lean unfolds both sides to the same
term.

Not formalized: the transport of the quantum SUF-CMA game along these repackagings (an
adversary against `sufCmaScheme leanParams` is an adversary against the statement's scheme with
its signing-port results repackaged). The proved theorems of `Proof.lean` are about the
statement's scheme; `Param/Bound.lean` states the parameterized bound for `sufCmaScheme p`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

open HashSig (Message HashInput)

namespace SphincsQuantumSecurity.Param

/-! ## The derived sizes are the statement's -/

example : leanParams.digestBits = HashSig.digestBits := rfl
example : leanParams.chainCount = Sphincs.chainCount := rfl
example : leanParams.counterBits = Sphincs.counterBits := rfl
example : leanParams.layerCount = Sphincs.layerCount := rfl
example : leanParams.indexBits = Sphincs.indexBits := rfl
example : leanParams.forsMessageByteCount = Sphincs.forsMessageByteCount := rfl
example : leanParams.treeIndexByteCount = Sphincs.treeIndexByteCount := rfl
example : leanParams.leafIndexByteCount = Sphincs.leafIndexByteCount := rfl
example : leanParams.digestByteCount = Sphincs.digestByteCount := rfl
example : leanParams.digestCallCount = Sphincs.digestCallCount := rfl
example : leanParams.targetSum = Sphincs.targetSum := rfl
example : leanParams.encodingAttemptLimit = Sphincs.encodingAttemptLimit := rfl
example : leanParams.signatureLimit = Sphincs.signatureLimit := rfl
example : Digest leanParams = HashSig.Digest := rfl
example : PublicParameter leanParams = HashSig.PublicParameter := rfl
example : Index leanParams = Sphincs.Index := rfl
example : TreeLeafIndex leanParams = Sphincs.TreeLeafIndex := rfl
example : MessageDigest leanParams = Sphincs.MessageDigest := rfl
example (layer : Layer leanParams) : layerHeight leanParams layer = Sphincs.layerHeight layer := rfl
example (layer : Layer leanParams) :
    bitsBelowLayer leanParams layer = Sphincs.bitsBelowLayer layer := rfl

/-! ## The repackagings -/

/-- The statement's public key of the generic one. -/
def toPublicKey (pk : PublicKey leanParams) : Sphincs.PublicKey := ⟨pk.publicSeed, pk.root⟩

/-- The statement's FORS opening of the generic one. -/
def toForsTreeOpening (o : ForsTreeOpening leanParams) : Sphincs.ForsTreeOpening :=
  ⟨o.secret, o.path⟩

/-- The statement's layer signature of the generic one. -/
def toLayerSignature {layer : Layer leanParams} (σ : LayerSignature leanParams layer) :
    Sphincs.LayerSignature layer :=
  ⟨σ.counter, σ.chainValues, σ.authenticationPath⟩

/-- The statement's signature of the generic one. -/
def toSignature (σ : Signature leanParams) : Sphincs.Signature :=
  ⟨σ.randomizer, fun κ ↦ toForsTreeOpening (σ.forsOpening κ), fun l ↦ toLayerSignature (σ.layers l)⟩

/-- The statement's forgery of the generic one. -/
def toForgery (f : Forgery leanParams) : Sphincs.Forgery := ⟨f.message, toSignature f.signature⟩

/-- The generic public key of the statement's. -/
def ofPublicKey (pk : Sphincs.PublicKey) : PublicKey leanParams := ⟨pk.publicSeed, pk.root⟩

/-- The generic expanded key of the statement's. -/
def toExpandedKey (k : KeyGenerationAndSigning.ExpandedKey leanParams) :
    Sphincs.KeyGenerationAndSigning.ExpandedKey :=
  ⟨k.secretSeed, k.secretPrfKey, k.publicSeed⟩

/-- The generic expanded key of the statement's. -/
def ofExpandedKey (k : Sphincs.KeyGenerationAndSigning.ExpandedKey) :
    KeyGenerationAndSigning.ExpandedKey leanParams :=
  ⟨k.secretSeed, k.secretPrfKey, k.publicSeed⟩

/-- The generic FORS opening of the statement's. -/
def ofForsTreeOpening (o : Sphincs.ForsTreeOpening) : ForsTreeOpening leanParams :=
  ⟨o.secret, o.path⟩

/-- The generic layer signature of the statement's. -/
def ofLayerSignature {layer : Layer leanParams} (σ : Sphincs.LayerSignature layer) :
    LayerSignature leanParams layer :=
  ⟨σ.counter, σ.chainValues, σ.authenticationPath⟩

/-- The generic signature of the statement's. -/
def ofSignature (σ : Sphincs.Signature) : Signature leanParams :=
  ⟨σ.randomizer, fun κ ↦ ofForsTreeOpening (σ.forsOpening κ), fun l ↦ ofLayerSignature (σ.layers l)⟩

/-- Key generation's result, repackaged. -/
def ofKeygenResult (r : Sphincs.PublicKey × List (List HashSig.Digest)) :
    PublicKey leanParams × List (List (Digest leanParams)) :=
  (ofPublicKey r.1, r.2)

/-- A FORS tree's root and opening, repackaged. -/
def ofForsTreeOpenResult (r : HashSig.Digest × Sphincs.ForsTreeOpening) :
    Digest leanParams × ForsTreeOpening leanParams :=
  (r.1, ofForsTreeOpening r.2)

/-- A FORS instance's key and openings, repackaged. -/
def ofForsOpenResult (r : HashSig.Digest × (Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening)) :
    Digest leanParams × (ForsTreeIndex leanParams → ForsTreeOpening leanParams) :=
  (r.1, fun κ ↦ ofForsTreeOpening (r.2 κ))

/-- A layer's signature and root, repackaged. -/
def ofSignLayerResult {layer : Layer leanParams}
    (r : Option (Sphincs.LayerSignature layer × HashSig.Digest)) :
    Option (LayerSignature leanParams layer × Digest leanParams) :=
  r.map fun r ↦ (ofLayerSignature r.1, r.2)

/-! ## The algorithms are the statement's

The non-recursive pieces are `rfl`. The recursive combinators (`walkChain`, `foldPath`,
`merkleLevelsFrom`, `verifyLayers`, `otsSignFrom`, `sequenceFin`) are generic copies of the
statement's, which are typed over its 128-bit digest; a copy and its original agree by induction,
and everything built from them by rewriting. -/

section
open LeanVM.Semantics (KeccakState)
variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The pieces, one by one. -/
example : truncateHash leanParams = HashSig.truncateHash := rfl
example : digestIndex leanParams = Sphincs.digestIndex := rfl
example : digestForsLeaves leanParams = Sphincs.digestForsLeaves := rfl
example : TargetSum.decodeDigest leanParams = Sphincs.TargetSum.decodeDigest := rfl
example (d : HashDomain leanParams) : hashDomainFields leanParams d =
    Sphincs.hashDomainFields (match d with
      | .chain l t e i s => .chain l t e i s
      | .leaf l t e => .leaf l t e
      | .node l t h j => .node l t h j
      | .encoding l t e => .encoding l t e
      | .forsLeaf i κ s => .forsLeaf i κ s
      | .forsNode i κ h j => .forsNode i κ h j
      | .forsRoots i => .forsRoots i) := by
  cases d <;> rfl
example (s : PublicParameter leanParams) (l : Layer leanParams) (t : TreeIndex leanParams)
    (e : TreeLeafIndex leanParams) (msg : Digest leanParams) (c : EncodingCounter leanParams) :
    Verification.encode leanParams π s l t e msg c = Sphincs.Verification.encode π s l t e msg c :=
  rfl

/-- Two binds of the same computation with pointwise equal continuations are equal (no monad
law needed). -/
theorem bindCongr {α β : Type} {x : m α} {f g : α → m β} (h : ∀ a, f a = g a) :
    x >>= f = x >>= g := by rw [funext h]

/-! ### The recursive combinators -/

/-- A chain walk is the statement's. -/
theorem walkChain_eq {c : ℕ} (step : Fin c → Digest leanParams → m (Digest leanParams)) :
    ∀ (start steps : ℕ) (value : Digest leanParams),
    walkChain leanParams step start steps value =
      HashSig.OverPermutation.walkChain step start steps value
  | _, 0, _ => rfl
  | start, steps + 1, value => by
      simp only [walkChain, HashSig.OverPermutation.walkChain, walkChain_eq step start steps]
      rfl

/-- A path fold is the statement's. -/
theorem foldPath_eq (node : ℕ → ℕ → HashInput → m (Digest leanParams)) (leafIndex : ℕ)
    (sibling : ℕ → Digest leanParams) : ∀ (l : ℕ) (value : Digest leanParams),
    foldPath leanParams node leafIndex sibling l value =
      HashSig.OverPermutation.foldPath node leafIndex sibling l value
  | 0, _ => rfl
  | l + 1, value => by
      simp only [foldPath, HashSig.OverPermutation.foldPath, foldPath_eq node leafIndex sibling l]
      rfl

/-- The Merkle levels are the statement's. -/
theorem merkleLevelsFrom_eq (node : ℕ → ℕ → HashInput → m (Digest leanParams)) :
    ∀ (remaining height : ℕ) (below : List (Digest leanParams)),
    merkleLevelsFrom leanParams node height below remaining =
      Sphincs.KeyGenerationAndSigning.merkleLevelsFrom node height below remaining
  | 0, _, _ => rfl
  | r + 1, height, below => by
      simp only [merkleLevelsFrom, Sphincs.KeyGenerationAndSigning.merkleLevelsFrom,
        merkleLevelsFrom_eq node r]
      rfl

theorem merkleLevels_eq (node : ℕ → ℕ → HashInput → m (Digest leanParams)) :
    merkleLevels leanParams node = Sphincs.KeyGenerationAndSigning.merkleLevels node := by
  funext leaves height
  exact merkleLevelsFrom_eq node height 0 leaves

/-! ### Verification

A `match` compiles to an auxiliary function of its own on each side, so a result that is matched
on is split into its cases (`bindCongr`, `cases`) before `rfl`. -/

/-- A chain of a one-time key is the statement's. -/
theorem chainWalk_eq (s : PublicParameter leanParams) (l : Layer leanParams)
    (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) (i : ChainIndex leanParams) :
    Verification.chainWalk leanParams π s l t e i = Sphincs.Verification.chainWalk π s l t e i := by
  funext a b v
  exact walkChain_eq _ a b v

/-- The tree fold is the statement's. -/
theorem treeFold_eq (s : PublicParameter leanParams) (l : Layer leanParams)
    (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) (path : ℕ → Digest leanParams) :
    Verification.treeFold leanParams π s l t e path = Sphincs.Verification.treeFold π s l t e path := by
  funext h v
  exact foldPath_eq _ _ _ h v

/-- The leaf a one-time signature recovers is the statement's. -/
theorem otsLeaf_eq (s : PublicParameter leanParams) (l : Layer leanParams)
    (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) (msg : Digest leanParams)
    (c : EncodingCounter leanParams) (v : ChainIndex leanParams → Digest leanParams) :
    Verification.otsLeaf leanParams π s l t e msg c v = Sphincs.Verification.otsLeaf π s l t e msg c v := by
  unfold Verification.otsLeaf Sphincs.Verification.otsLeaf Verification.recoverChain
    Sphincs.Verification.recoverChain
  simp only [chainWalk_eq]
  refine bindCongr fun r ↦ ?_
  cases r <;> rfl

theorem layerPath_eq (σ : Signature leanParams) (l : Layer leanParams) :
    Verification.layerPath leanParams σ l = Sphincs.Verification.layerPath (toSignature σ) l := rfl

/-- **The walk up the hypertree is the statement's** (induction on the layers left). -/
theorem verifyLayers_eq (seed : PublicParameter leanParams) (idx : Index leanParams)
    (σ : Signature leanParams) : ∀ (n : ℕ) (msg : Digest leanParams),
    Verification.verifyLayers leanParams π seed idx σ n msg =
      Sphincs.Verification.verifyLayers π seed idx (toSignature σ) n msg
  | 0, _ => rfl
  | n + 1, msg => by
      simp only [Verification.verifyLayers, Sphincs.Verification.verifyLayers,
        verifyLayers_eq seed idx σ n, otsLeaf_eq, treeFold_eq]
      refine dite_congr rfl (fun h ↦ ?_) (fun _ ↦ rfl)
      refine bindCongr fun r ↦ ?_
      cases r <;> rfl

theorem messageDigest_eq (pk : PublicKey leanParams) (R : Randomizer leanParams) (msg : Message) :
    Verification.messageDigest leanParams π pk R msg =
      Sphincs.Verification.messageDigest π (toPublicKey pk) R msg := rfl

theorem forsRecover_eq (seed : PublicParameter leanParams) (idx : Index leanParams)
    (leaves : ForsTreeIndex leanParams → ForsLeafIndex leanParams)
    (opening : ForsTreeIndex leanParams → ForsTreeOpening leanParams) :
    Verification.forsRecover leanParams π seed idx leaves opening =
      Sphincs.Verification.forsRecover π seed idx leaves fun κ ↦ toForsTreeOpening (opening κ) :=
  rfl

/-- **Verification is the statement's.** -/
theorem verify_eq (pk : PublicKey leanParams) (msg : Message) (σ : Signature leanParams) :
    Verification.verify leanParams π pk msg σ =
      Sphincs.Verification.verify π (toPublicKey pk) msg (toSignature σ) := by
  unfold Verification.verify Sphincs.Verification.verify
  simp only [verifyLayers_eq, messageDigest_eq, forsRecover_eq]
  refine bindCongr fun dg ↦ bindCongr fun fk ↦ bindCongr fun r ↦ ?_
  cases r <;> rfl

/-! ### Signing: the pieces without monad laws -/

theorem prfMessage_eq (prf : HashSig.HashOutput) (r : Digest leanParams) (msg : Message) :
    KeyGenerationAndSigning.prfMessage leanParams π prf r msg =
      Sphincs.KeyGenerationAndSigning.prfMessage π prf r msg := rfl

theorem otsSecrets_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams) (l : Layer leanParams)
    (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) :
    KeyGenerationAndSigning.otsSecrets leanParams π key l t e =
      Sphincs.KeyGenerationAndSigning.otsSecrets π (toExpandedKey key) l t e := rfl

theorem forsSecret_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams) (idx : Index leanParams)
    (κ : ForsTreeIndex leanParams) (s : ForsLeafIndex leanParams) :
    KeyGenerationAndSigning.forsSecret leanParams π key idx κ s =
      Sphincs.KeyGenerationAndSigning.forsSecret π (toExpandedKey key) idx κ s := rfl

/-- The one-time leaf is the statement's. -/
theorem otsPublicLeaf_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (l : Layer leanParams) (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) :
    KeyGenerationAndSigning.otsPublicLeaf leanParams π key l t e =
      Sphincs.KeyGenerationAndSigning.otsPublicLeaf π (toExpandedKey key) l t e := by
  unfold KeyGenerationAndSigning.otsPublicLeaf Sphincs.KeyGenerationAndSigning.otsPublicLeaf
  simp only [chainWalk_eq]
  rfl

/-- A tree's levels are the statement's. -/
theorem treeLevels_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (l : Layer leanParams) (t : TreeIndex leanParams) :
    KeyGenerationAndSigning.treeLevels leanParams π key l t =
      Sphincs.KeyGenerationAndSigning.treeLevels π (toExpandedKey key) l t := by
  unfold KeyGenerationAndSigning.treeLevels Sphincs.KeyGenerationAndSigning.treeLevels
  simp only [otsPublicLeaf_eq, merkleLevels_eq]
  rfl

/-- The counter search is the statement's. -/
theorem otsSignFrom_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (l : Layer leanParams) (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams)
    (msg : Digest leanParams) : ∀ (attempts counter : ℕ),
    KeyGenerationAndSigning.otsSignFrom leanParams π key l t e msg attempts counter =
      Sphincs.KeyGenerationAndSigning.otsSignFrom π (toExpandedKey key) l t e msg attempts counter
  | 0, _ => rfl
  | a + 1, c => by
      simp only [KeyGenerationAndSigning.otsSignFrom, Sphincs.KeyGenerationAndSigning.otsSignFrom,
        otsSignFrom_eq key l t e msg a, chainWalk_eq]
      refine bindCongr fun r ↦ ?_
      cases r <;> rfl

theorem otsSign_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams) (l : Layer leanParams)
    (t : TreeIndex leanParams) (e : TreeLeafIndex leanParams) (msg : Digest leanParams) :
    KeyGenerationAndSigning.otsSign leanParams π key l t e msg =
      Sphincs.KeyGenerationAndSigning.otsSign π (toExpandedKey key) l t e msg :=
  otsSignFrom_eq π key l t e msg _ _

/-- The three layers' signatures, repackaged. -/
theorem layerSignatures_eq (b : Sphincs.LayerSignature 0) (mi : Sphincs.LayerSignature 1)
    (t : Sphincs.LayerSignature 2) :
    KeyGenerationAndSigning.layerSignatures leanParams (ofLayerSignature b) (ofLayerSignature mi)
        (ofLayerSignature t) =
      fun l ↦ ofLayerSignature (Sphincs.KeyGenerationAndSigning.layerSignatures b mi t l) := by
  funext l
  match l with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-! ### Signing: the monadic structure, repackaged

The statement's signer and key generator return the statement's records; the generic ones return
the generic records. Each generic computation is the statement's with its result repackaged
(`ofKeygenResult <$> …`), which needs the monad laws (`map_eq_pure_bind`, `bind_assoc`,
`pure_bind`). -/

variable [LawfulMonad m]

/-- The key expansion is the statement's. -/
theorem expandKey_eq (seed : SecretKey) :
    KeyGenerationAndSigning.expandKey leanParams π seed =
      ofExpandedKey <$> Sphincs.KeyGenerationAndSigning.expandKey π seed := by
  unfold Sphincs.KeyGenerationAndSigning.expandKey KeyGenerationAndSigning.expandKey
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- Key generation's core is the statement's. -/
theorem keygenInternal_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams) :
    KeyGenerationAndSigning.keygenInternal leanParams π key =
      ofKeygenResult <$> Sphincs.KeyGenerationAndSigning.keygenInternal π (toExpandedKey key) := by
  unfold Sphincs.KeyGenerationAndSigning.keygenInternal KeyGenerationAndSigning.keygenInternal
  simp only [treeLevels_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- **Key generation is the statement's.** -/
theorem keygenFromSeed_eq (seed : SecretKey) :
    KeyGenerationAndSigning.keygenFromSeed leanParams π seed =
      (fun r ↦ (ofPublicKey r.1, r.2)) <$> Sphincs.KeyGenerationAndSigning.keygenFromSeed π seed := by
  unfold Sphincs.KeyGenerationAndSigning.keygenFromSeed KeyGenerationAndSigning.keygenFromSeed
  simp only [expandKey_eq, keygenInternal_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  refine bindCongr fun key ↦ bindCongr fun r ↦ ?_
  obtain ⟨pk, top⟩ := r
  simp only [ofKeygenResult, pure_bind]

/-- `sequenceFin` commutes with a map of the results. -/
theorem sequenceFin_map {α β : Type} (f : α → β) : ∀ {n : ℕ} (g : Fin n → m α),
    HashSig.OverPermutation.sequenceFin (fun i ↦ f <$> g i) =
      (fun v ↦ f ∘ v) <$> HashSig.OverPermutation.sequenceFin g
  | 0, g => by
      simp only [HashSig.OverPermutation.sequenceFin, map_pure]
      exact congrArg pure (funext fun i ↦ i.elim0)
  | n + 1, g => by
      simp only [HashSig.OverPermutation.sequenceFin]
      rw [sequenceFin_map f fun i : Fin n ↦ g i.succ]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      refine bindCongr fun head ↦ bindCongr fun tail ↦ ?_
      exact congrArg pure (funext fun i ↦ by cases i using Fin.cases <;> rfl)

/-- A FORS tree's root and opening are the statement's. -/
theorem forsTreeOpen_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (idx : Index leanParams) (κ : ForsTreeIndex leanParams) (s : ForsLeafIndex leanParams) :
    KeyGenerationAndSigning.forsTreeOpen leanParams π key idx κ s =
      ofForsTreeOpenResult <$>
        Sphincs.KeyGenerationAndSigning.forsTreeOpen π (toExpandedKey key) idx κ s := by
  unfold Sphincs.KeyGenerationAndSigning.forsTreeOpen KeyGenerationAndSigning.forsTreeOpen
  simp only [merkleLevels_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- A FORS instance's key and opening are the statement's. -/
theorem forsOpen_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (idx : Index leanParams) (leaves : ForsTreeIndex leanParams → ForsLeafIndex leanParams) :
    KeyGenerationAndSigning.forsOpen leanParams π key idx leaves =
      ofForsOpenResult <$>
        Sphincs.KeyGenerationAndSigning.forsOpen π (toExpandedKey key) idx leaves := by
  unfold Sphincs.KeyGenerationAndSigning.forsOpen KeyGenerationAndSigning.forsOpen
  simp only [forsTreeOpen_eq, sequenceFin_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- A layer's signature is the statement's. -/
theorem signLayer_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (top : List (List (Digest leanParams))) (idx : Index leanParams) (l : Layer leanParams)
    (msg : Digest leanParams) :
    KeyGenerationAndSigning.signLayer leanParams π key top idx l msg =
      ofSignLayerResult <$>
        Sphincs.KeyGenerationAndSigning.signLayer π (toExpandedKey key) top idx l msg := by
  unfold Sphincs.KeyGenerationAndSigning.signLayer KeyGenerationAndSigning.signLayer
  simp only [otsSign_eq, treeLevels_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  refine bindCongr fun r ↦ ?_
  cases r with
  | none => simp only [ofSignLayerResult, Option.map_none, pure_bind]
  | some r =>
    obtain ⟨c, v⟩ := r
    simp only [ofSignLayerResult, Option.map_some, bind_assoc, pure_bind]
    by_cases hl : l = topLayer leanParams
    · rw [ite_eq_left hl, ite_eq_left (show @Eq Sphincs.Layer l Sphincs.topLayer from hl)]
      erw [pure_bind, pure_bind]
      rfl
    · rw [ite_eq_right hl, ite_eq_right (show ¬ @Eq Sphincs.Layer l Sphincs.topLayer from hl)]
      simp only [bind_assoc, pure_bind]
      refine bindCongr fun levels ↦ ?_
      rfl

/-- **Signing with the expanded key is the statement's.** -/
theorem signWithExpandedKey_eq (key : KeyGenerationAndSigning.ExpandedKey leanParams)
    (msg : Message) :
    KeyGenerationAndSigning.signWithExpandedKey leanParams π key msg =
      Option.map ofSignature <$>
        Sphincs.KeyGenerationAndSigning.signWithExpandedKey π (toExpandedKey key) msg := by
  unfold Sphincs.KeyGenerationAndSigning.signWithExpandedKey
    KeyGenerationAndSigning.signWithExpandedKey
  simp only [keygenInternal_eq, prfMessage_eq, messageDigest_eq, forsOpen_eq, signLayer_eq,
    map_eq_pure_bind, bind_assoc, pure_bind]
  refine bindCongr fun r ↦ ?_
  obtain ⟨pk, top⟩ := r
  simp only [ofKeygenResult, bind_assoc, pure_bind]
  refine bindCongr fun R ↦ bindCongr fun dg ↦ bindCongr fun fo ↦ ?_
  obtain ⟨fk, fop⟩ := fo
  simp only [ofForsOpenResult, bind_assoc, pure_bind]
  refine bindCongr fun s0 ↦ ?_
  cases s0 with
  | none => simp only [ofSignLayerResult, Option.map_none, pure_bind]
  | some s0 =>
    obtain ⟨b, br⟩ := s0
    simp only [ofSignLayerResult, Option.map_some, bind_assoc, pure_bind]
    refine bindCongr fun s1 ↦ ?_
    cases s1 with
    | none => simp only [ofSignLayerResult, Option.map_none, pure_bind]
    | some s1 =>
      obtain ⟨mi, mr⟩ := s1
      simp only [ofSignLayerResult, Option.map_some, bind_assoc, pure_bind]
      refine bindCongr fun s2 ↦ ?_
      cases s2 with
      | none => simp only [ofSignLayerResult, Option.map_none, pure_bind]
      | some s2 =>
        obtain ⟨t, _⟩ := s2
        simp only [ofSignLayerResult, Option.map_some, bind_assoc, pure_bind]
        refine congrArg (fun L : (l : Layer leanParams) → LayerSignature leanParams l ↦
          (pure (some (⟨R, fun κ ↦ ofForsTreeOpening (fop κ), L⟩ : Signature leanParams)) :
            m (Option (Signature leanParams)))) ?_
        exact layerSignatures_eq b mi t

/-- **Signing is the statement's.** -/
theorem sign_eq (sk : SecretKey) (msg : Message) :
    KeyGenerationAndSigning.sign leanParams π sk msg =
      Option.map ofSignature <$> Sphincs.KeyGenerationAndSigning.sign π sk msg := by
  unfold Sphincs.KeyGenerationAndSigning.sign KeyGenerationAndSigning.sign
  simp only [expandKey_eq, signWithExpandedKey_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

end

end SphincsQuantumSecurity.Param

end
