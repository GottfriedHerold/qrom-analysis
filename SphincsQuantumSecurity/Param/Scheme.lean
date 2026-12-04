module

public import Statement.LeanSphincs

/-!
# leanSPHINCS over its parameters

The statement's leanSPHINCS (`Statement/LeanSphincs.lean`) with its constants replaced by the
fields of `Params`: the hash output length `n = 8 · digestBytes` (the digest, the public parameter
`PK.seed` and the randomizer are all `Trunc_{digestBytes}(H(…))`), WOTS+C's target sum, counter
width and attempt limit, the hypertree's layer heights (three layers, the two lower ones of equal
height, the top one at least as high), FORS's tree count `k` and height `a`, and the signature
limit `N`. Everything else is the statement's: Keccak-256 over the permutation `π` (`keccakHash`),
the 256-bit master seed and message, the addresses, the digit width `w = 2` (`v = 4 ·
digestBytes` chains cover the digest), the digest layout of FIPS 205's Algorithm 19 with its
byte counts derived from `k`, `a` and the heights, and `⌈digestByteCount / 32⌉` calls of `H_msg`.

Every definition is the statement's with the constant replaced by the parameter, in the same
order and shape, so that at `leanParams` (`Instance.lean`) each one is definitionally the
statement's. Parameter-free definitions are reused from the statement unchanged (`Address`,
`makeAddress`, `bigEndianBytes`, `littleEndianBytes`, `framedMessage`, `keyDerivationInput`,
`merkleLevels`, `levelNode`, `sequenceFin`, `walkChain`, `foldPath`, `keccakHash`).

No security claim is made here; the parameterized bound and its statement are in
`Param/Bound.lean`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open HashSig (MasterSeed HashOutput Message HashInput littleEndianBytes WinternitzDigit chainLength
  winternitzBits ChainStep)
open Sphincs (Address AddressType makeAddress bigEndianBytes seedTag contextString framedMessage)

namespace SphincsQuantumSecurity.Param

/-! ## The parameters -/

/-- The parameters of a leanSPHINCS variant. -/
structure Params where
  /-- `n / 8`: the bytes of a digest, of `PK.seed` and of the randomizer (`16`). -/
  digestBytes : ℕ
  /-- `T`, the digit sum of a WOTS+C codeword (`128`). -/
  targetSum : ℕ
  /-- The bytes of the encoding counter (`4`). -/
  counterBytes : ℕ
  /-- `C_max`, the encoding counters tried per one-time signature (`2^32`). -/
  encodingAttemptLimit : ℕ
  /-- The height of the two lower layers' trees (`8`). -/
  lowerHeight : ℕ
  /-- The height of the top layer's tree (`10`). -/
  topHeight : ℕ
  /-- `k`, the trees of a FORS instance (`24`). -/
  forsTreeCount : ℕ
  /-- `a`, the height of a FORS tree (`10`). -/
  forsTreeHeight : ℕ
  /-- `N`, the signatures a key makes at most (`1,182,000,000`). -/
  signatureLimit : ℕ
  /-- The top tree is at least as high as the lower ones (every leaf index fits in
  `TreeLeafIndex`). -/
  lower_le_top : lowerHeight ≤ topHeight

namespace Params

variable (p : Params)

/-- `n`, a digest's bits. -/
abbrev digestBits : ℕ := 8 * p.digestBytes
/-- `v`, the chains of a one-time key: `4` digits of `w = 2` bits per digest byte. -/
abbrev chainCount : ℕ := 4 * p.digestBytes
/-- The counter's bits. -/
abbrev counterBits : ℕ := 8 * p.counterBytes
/-- `d`, the layers of the hypertree: `3`. -/
abbrev layerCount (_ : Params) : ℕ := 3
/-- `h`, the bits of an index: `h_0 + (h_1 + h_2)`. -/
abbrev indexBits : ℕ := p.lowerHeight + (p.lowerHeight + p.topHeight)
/-- `⌈k a / 8⌉`, the bytes of the FORS message `md`. -/
abbrev forsMessageByteCount : ℕ := (p.forsTreeCount * p.forsTreeHeight + 7) / 8
/-- `⌈(h - h_0) / 8⌉`, the bytes of the tree index. -/
abbrev treeIndexByteCount : ℕ := (p.lowerHeight + p.topHeight + 7) / 8
/-- `⌈h_0 / 8⌉`, the bytes of the bottom leaf index. -/
abbrev leafIndexByteCount : ℕ := (p.lowerHeight + 7) / 8
/-- `m`, the bytes of `H_msg`. -/
abbrev digestByteCount : ℕ := p.forsMessageByteCount + p.treeIndexByteCount + p.leafIndexByteCount
/-- The Keccak-256 calls that give them, `⌈m / 32⌉`. -/
abbrev digestCallCount : ℕ := (p.digestByteCount + 31) / 32

end Params

variable (p : Params)

/-- `l`, a layer of the hypertree, counted from the bottom. -/
abbrev Layer := Fin p.layerCount

/-- `h_l`, the height of each tree of layer `l`: the lower height below the top layer. -/
def layerHeight (layer : Layer p) : ℕ := if layer.val = 2 then p.topHeight else p.lowerHeight

/-- The top layer, `d - 1`. -/
def topLayer : Layer p := ⟨2, Nat.lt_succ_self 2⟩

/-- `β_l = h_0 + ... + h_{l-1}`, the index bits below layer `l`. -/
def bitsBelowLayer (layer : Layer p) : ℕ := p.lowerHeight * layer.val

theorem layerHeight_le_top (layer : Layer p) : layerHeight p layer ≤ p.topHeight := by
  unfold layerHeight
  split
  · exact le_rfl
  · exact p.lower_le_top

/-- A digest, `n` bits. -/
abbrev Digest := BitVec p.digestBits
/-- The public parameter `PK.seed`, `n` bits. -/
abbrev PublicParameter := BitVec p.digestBits
/-- A signature's randomizer, one digest. -/
abbrev Randomizer := Digest p
/-- `idx`, an index. -/
abbrev Index := Fin (2 ^ p.indexBits)
/-- `τ`, a tree of a layer. -/
abbrev TreeIndex := Fin (2 ^ p.indexBits)
/-- `e`, a leaf of a tree. -/
abbrev TreeLeafIndex := Fin (2 ^ p.topHeight)
/-- `c`, the WOTS+C encoding counter. -/
abbrev EncodingCounter := BitVec p.counterBits
/-- `i`, a chain of a one-time key. -/
abbrev ChainIndex := Fin p.chainCount
/-- The `v` digits a codeword assigns to the chains. -/
abbrev Encoding := ChainIndex p → WinternitzDigit
/-- The secret key: `SK.seed`. -/
abbrev SecretKey := MasterSeed
/-- `κ`, a tree of a FORS instance. -/
abbrev ForsTreeIndex := Fin p.forsTreeCount
/-- `s`, a leaf of a FORS tree. -/
abbrev ForsLeafIndex := Fin (2 ^ p.forsTreeHeight)

/-- `Trunc_{n/8}`: the low `n` bits of a hash output. -/
def truncateHash (output : HashOutput) : Digest p := output.extractLsb' 0 p.digestBits

/-- `d_0 || ... || d_{m-1}`, `n / 8` bytes each. -/
def digestsPayload {m : ℕ} (digests : Fin m → Digest p) : HashInput :=
  (List.ofFn digests).flatMap (littleEndianBytes p.digestBytes)

/-- `prefix || address || payload`, the input of the tweakable hash. -/
def hasherInput (hashPrefix : PublicParameter p) (address payload : HashInput) : HashInput :=
  littleEndianBytes p.digestBytes hashPrefix ++ address ++ payload

/-- The two children of a Merkle node. -/
def nodePayload (left right : Digest p) : HashInput :=
  littleEndianBytes p.digestBytes left ++ littleEndianBytes p.digestBytes right

/-! ### Chains, Merkle paths and trees over `n`-bit digests (the statement's `walkChain`,
`foldPath`, `levelNode`, `merkleLevels` are typed over its 128-bit digest). -/

section combinators

variable {m : Type → Type} [Monad m]

/-- `steps` steps of a hash chain from position `start` (the statement's `walkChain`). -/
def walkChain {stepFunctionCount : ℕ}
    (step : Fin stepFunctionCount → Digest p → m (Digest p)) :
    ℕ → ℕ → Digest p → m (Digest p)
  | _, 0, value => pure value
  | start, steps + 1, value => do
      let previous ← walkChain step start steps value
      if h : start + steps < stepFunctionCount then step ⟨start + steps, h⟩ previous else pure 0

/-- Fold a leaf and its path up `levels` levels (the statement's `foldPath`). -/
def foldPath (node : ℕ → ℕ → HashInput → m (Digest p)) (leafIndex : ℕ)
    (siblingAtLevel : ℕ → Digest p) : ℕ → Digest p → m (Digest p)
  | 0, value => pure value
  | l + 1, value => do
      let current ← foldPath node leafIndex siblingAtLevel l value
      node l (leafIndex / 2 ^ (l + 1))
        (if leafIndex.testBit l then nodePayload p (siblingAtLevel l) current
          else nodePayload p current (siblingAtLevel l))

/-- Node `index` of a level, `0` past its end. -/
def levelNode (levels : List (List (Digest p))) (level index : ℕ) : Digest p :=
  (levels.getD level []).getD index 0

/-- The levels from `below` at height `height`, up `remaining` levels. -/
def merkleLevelsFrom (node : ℕ → ℕ → HashInput → m (Digest p)) (height : ℕ)
    (below : List (Digest p)) : ℕ → m (List (List (Digest p)))
  | 0 => pure [below]
  | remaining + 1 => do
      let above ← (List.range (below.length / 2)).mapM fun j ↦
        node (height + 1) j (nodePayload p (below.getD (2 * j) 0) (below.getD (2 * j + 1) 0))
      return below :: (← merkleLevelsFrom node (height + 1) above remaining)

/-- The levels of a tree `height` levels over `leaves`, the leaves first. -/
def merkleLevels (node : ℕ → ℕ → HashInput → m (Digest p)) (leaves : List (Digest p))
    (height : ℕ) : m (List (List (Digest p))) :=
  merkleLevelsFrom p node 0 leaves height

end combinators

/-- `K_l(idx)`'s tree. -/
def treeOfIndex (layer : Layer p) (index : Index p) : TreeIndex p :=
  ⟨index.val / 2 ^ (bitsBelowLayer p layer + layerHeight p layer),
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt⟩

/-- `K_l(idx)`'s leaf. -/
def leafOfIndex (layer : Layer p) (index : Index p) : TreeLeafIndex p :=
  ⟨index.val / 2 ^ bitsBelowLayer p layer % 2 ^ layerHeight p layer,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (layerHeight_le_top p layer))⟩

/-- A number read as a leaf of a tree. -/
def leafOfNat (value : ℕ) : TreeLeafIndex p :=
  ⟨value % 2 ^ p.topHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A number read as a leaf of a FORS tree. -/
def forsLeafOfNat (value : ℕ) : ForsLeafIndex p :=
  ⟨value % 2 ^ p.forsTreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-! ## Keys and signatures -/

/-- The public key, `PK.seed` then `PK.root`. -/
structure PublicKey where
  /-- `PK.seed`. -/
  publicSeed : PublicParameter p
  /-- `PK.root`. -/
  root : Digest p
deriving DecidableEq

/-- One FORS tree's opening. -/
structure ForsTreeOpening where
  /-- The selected leaf's secret. -/
  secret : Digest p
  /-- The siblings from the leaf up. -/
  path : Fin p.forsTreeHeight → Digest p
deriving DecidableEq

/-- What a signature carries for layer `l`. -/
structure LayerSignature (layer : Layer p) where
  /-- The WOTS+C counter. -/
  counter : EncodingCounter p
  /-- Chain `i` opened to its codeword digit. -/
  chainValues : ChainIndex p → Digest p
  /-- The siblings from the key's leaf up to its tree's root. -/
  authenticationPath : Fin (layerHeight p layer) → Digest p
deriving DecidableEq

/-- A signature: the randomizer, the FORS opening, each layer's signature. -/
structure Signature where
  /-- The randomizer `R`. -/
  randomizer : Randomizer p
  /-- The FORS opening, one per tree. -/
  forsOpening : ForsTreeIndex p → ForsTreeOpening p
  /-- Each layer's signature, bottom first. -/
  layers : (layer : Layer p) → LayerSignature p layer
deriving DecidableEq

/-- A claimed forgery. -/
structure Forgery where
  /-- The message. -/
  message : Message
  /-- Its claimed signature. -/
  signature : Signature p
deriving DecidableEq

/-! ## Addresses and hash domains -/

/-- The tree index of node `node` at height `height` of FORS tree `κ`. -/
def forsTreeIndex (forsTree : ForsTreeIndex p) (height node : ℕ) : ℕ :=
  forsTree.val * 2 ^ (p.forsTreeHeight - height) + node

/-- The hash domains of `F`, `H` and `T_l`. -/
inductive HashDomain where
  /-- A chain step. -/
  | chain (layer : Layer p) (tree : TreeIndex p) (leaf : TreeLeafIndex p) (chainIndex : ChainIndex p)
      (step : ChainStep)
  /-- A one-time key's leaf. -/
  | leaf (layer : Layer p) (tree : TreeIndex p) (leaf : TreeLeafIndex p)
  /-- A node of a tree of the hypertree. -/
  | node (layer : Layer p) (tree : TreeIndex p) (height : ℕ) (nodeIndex : ℕ)
  /-- A WOTS+C encoding. -/
  | encoding (layer : Layer p) (tree : TreeIndex p) (leaf : TreeLeafIndex p)
  /-- A FORS leaf. -/
  | forsLeaf (index : Index p) (forsTree : ForsTreeIndex p) (forsLeaf : ForsLeafIndex p)
  /-- A FORS node. -/
  | forsNode (index : Index p) (forsTree : ForsTreeIndex p) (height : ℕ) (node : ℕ)
  /-- The FORS public key of an instance. -/
  | forsRoots (index : Index p)
deriving DecidableEq

/-- The address of a hash domain (as the statement's `hashDomainFields`). -/
def hashDomainFields : HashDomain p → Address
  | .chain layer tree leaf chainIndex step =>
      makeAddress layer.val tree.val .wotsHash leaf.val chainIndex.val step.val
  | .leaf layer tree leaf => makeAddress layer.val tree.val .wotsPublicKey leaf.val 0 0
  | .node layer tree height nodeIndex => makeAddress layer.val tree.val .tree 0 height nodeIndex
  | .encoding layer tree leaf => makeAddress layer.val tree.val .wotsEncoding leaf.val 0 0
  | .forsLeaf index forsTree forsLeaf =>
      makeAddress 0 (treeOfIndex p 0 index).val .forsTree (leafOfIndex p 0 index).val 0
        (forsTreeIndex p forsTree 0 forsLeaf.val)
  | .forsNode index forsTree height node =>
      makeAddress 0 (treeOfIndex p 0 index).val .forsTree (leafOfIndex p 0 index).val height
        (forsTreeIndex p forsTree height node)
  | .forsRoots index =>
      makeAddress 0 (treeOfIndex p 0 index).val .forsRoots (leafOfIndex p 0 index).val 0 0

/-- The secrets, one `PRF` call on `SK.seed` each. -/
inductive KeygenDomain where
  /-- The start of a chain. -/
  | oneTimeChain (layer : Layer p) (tree : TreeIndex p) (leaf : TreeLeafIndex p)
      (chainIndex : ChainIndex p)
  /-- The secret of a FORS leaf. -/
  | forsSecret (index : Index p) (forsTree : ForsTreeIndex p) (forsLeaf : ForsLeafIndex p)
deriving DecidableEq

/-- The address of a secret. -/
def keygenDomainFields : KeygenDomain p → Address
  | .oneTimeChain layer tree leaf chainIndex =>
      makeAddress layer.val tree.val .wotsPrf leaf.val chainIndex.val 0
  | .forsSecret index forsTree forsLeaf =>
      makeAddress 0 (treeOfIndex p 0 index).val .forsPrf (leafOfIndex p 0 index).val 0
        (forsTreeIndex p forsTree 0 forsLeaf.val)

/-- `PK.seed ‖ ADRS ‖ M`. -/
def addressedHashInput (publicSeed : PublicParameter p) (address : Address)
    (payload : HashInput) : HashInput :=
  hasherInput p publicSeed address.toBytes payload

/-! ## The message digest -/

/-- A digest call `i`. -/
abbrev DigestCall := Fin p.digestCallCount

/-- `H_msg`'s `m` bytes. -/
abbrev MessageDigest := BitVec (8 * p.digestByteCount)

/-- `D_0 ‖ D_1 ‖ …` as one little-endian number, call `i` in bits `256 i` on. -/
def digestValue (outputs : DigestCall p → HashOutput) : ℕ :=
  ∑ call : DigestCall p, (outputs call).toNat * 2 ^ (256 * call.val)

/-- `Trunc_m(D_0 ‖ D_1 ‖ …)`. -/
def truncateMessageDigest (outputs : DigestCall p → HashOutput) : MessageDigest p :=
  BitVec.ofNat (8 * p.digestByteCount) (digestValue p outputs)

/-- Byte `position` of the digest. -/
def messageDigestByte (digest : MessageDigest p) (position : ℕ) : ℕ :=
  (digest.extractLsb' (8 * position) 8).toNat

/-- Bit `position` of the digest, each byte's most significant bit first. -/
def messageDigestBit (digest : MessageDigest p) (position : ℕ) : ℕ :=
  messageDigestByte p digest (position / 8) / 2 ^ (7 - position % 8) % 2

/-- The `count` bytes from byte `start`, a big-endian integer. -/
def messageDigestBigEndian (digest : MessageDigest p) (start count : ℕ) : ℕ :=
  (List.range count).foldl (fun value j ↦ 256 * value + messageDigestByte p digest (start + j)) 0

/-- `x < 2^a`, `y < 2^b`: `x · 2^b + y < 2^(b + a)`. -/
theorem lt_two_pow_add {x y a b : ℕ} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x * 2 ^ b + y < 2 ^ (b + a) :=
  calc x * 2 ^ b + y < x * 2 ^ b + 2 ^ b := by omega
    _ = (x + 1) * 2 ^ b := by ring
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ hx
    _ = 2 ^ (b + a) := by rw [pow_add, mul_comm]

/-- `idx`: the tree index bytes cut to `h - h_0` bits, then the leaf bytes cut to `h_0` bits. -/
def digestIndex (digest : MessageDigest p) : Index p :=
  ⟨messageDigestBigEndian p digest p.forsMessageByteCount p.treeIndexByteCount %
      2 ^ (p.lowerHeight + p.topHeight) * 2 ^ p.lowerHeight +
    messageDigestBigEndian p digest (p.forsMessageByteCount + p.treeIndexByteCount)
      p.leafIndexByteCount % 2 ^ p.lowerHeight,
    lt_two_pow_add (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))⟩

/-- `s_κ`, the `a` bits of `md` from bit `a κ`, most significant first. -/
def digestForsLeaves (digest : MessageDigest p) : ForsTreeIndex p → ForsLeafIndex p :=
  fun forsTree ↦ forsLeafOfNat p ((List.range p.forsTreeHeight).foldl
    (fun value j ↦ 2 * value + messageDigestBit p digest (p.forsTreeHeight * forsTree.val + j)) 0)

/-! ## The target-sum code -/

namespace TargetSum

/-- The digit sum of a word. -/
def sum (x : Encoding p) : ℕ := ∑ i, (x i).val

/-- Membership in the code: digit sum `T`. -/
abbrev Valid (x : Encoding p) : Prop := sum p x = p.targetSum

/-- `base_2b(D, w, v)`: digit `i` is two bits of byte `⌊i / 4⌋`, most significant first. -/
def base2bDigits (digest : Digest p) : Encoding p := fun i ↦
  (digest.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) winternitzBits).toFin

/-- A digest decodes exactly when its digits reach the target sum. -/
def decodeDigest (digest : Digest p) : Option (Encoding p) :=
  if Valid p (base2bDigits p digest) then some (base2bDigits p digest) else none

end TargetSum

/-! ## The algorithms, over a permutation `π` of the Keccak state in any monad -/

namespace Verification

open LeanVM.Semantics (KeccakState)
open HashSig.OverPermutation (sequenceFin keccakHash)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `Trunc_{n/8}(H(PK.seed ‖ ADRS ‖ M))`. -/
def addressedHash (publicSeed : PublicParameter p) (address : Address) (payload : HashInput) :
    m (Digest p) := do
  return truncateHash p (← keccakHash π (addressedHashInput p publicSeed address payload))

/-- `F`, `H` and `T_l` at a hash domain's address. -/
abbrev tweakableHash (publicSeed : PublicParameter p) (domain : HashDomain p)
    (payload : HashInput) : m (Digest p) :=
  addressedHash p π publicSeed (hashDomainFields p domain) payload

/-- Chain `i` of a one-time key. -/
def chainWalk (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (chainIndex : ChainIndex p) : ℕ → ℕ → Digest p → m (Digest p) :=
  walkChain p fun step value ↦
    tweakableHash p π publicSeed (.chain layer tree leaf chainIndex step)
      (littleEndianBytes p.digestBytes value)

/-- The verifier's half of a chain. -/
def recoverChain (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (chainIndex : ChainIndex p) (digit : WinternitzDigit)
    (value : Digest p) : m (Digest p) :=
  chainWalk p π publicSeed layer tree leaf chainIndex digit.val (chainLength - 1 - digit.val) value

/-- The one-time leaf: `T_v` of the chain ends. -/
def leafHash (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (endpoints : ChainIndex p → Digest p) : m (Digest p) :=
  tweakableHash p π publicSeed (.leaf layer tree leaf) (digestsPayload p endpoints)

/-- `Enc(K, M, c)`. -/
def encode (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (message : Digest p) (counter : EncodingCounter p) :
    m (Option (Encoding p)) := do
  let digest ← tweakableHash p π publicSeed (.encoding layer tree leaf)
    (littleEndianBytes p.digestBytes message ++ bigEndianBytes p.counterBytes counter)
  return TargetSum.decodeDigest p digest

/-- The leaf a claimed one-time signature recovers. -/
def otsLeaf (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (message : Digest p) (counter : EncodingCounter p)
    (values : ChainIndex p → Digest p) : m (Option (Digest p)) := do
  let some encoding ← encode p π publicSeed layer tree leaf message counter | return none
  let endpoints ← sequenceFin fun chainIndex ↦
    recoverChain p π publicSeed layer tree leaf chainIndex (encoding chainIndex) (values chainIndex)
  let value ← leafHash p π publicSeed layer tree leaf endpoints
  return some value

/-- Fold the key's leaf value and a path into its tree's root. -/
def treeFold (publicSeed : PublicParameter p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (path : ℕ → Digest p) : ℕ → Digest p → m (Digest p) :=
  foldPath p
    (fun level nodeIndex ↦ tweakableHash p π publicSeed (.node layer tree (level + 1) nodeIndex))
    leaf.val path

/-- A FORS leaf: `F` of its secret. -/
def forsLeafHash (publicSeed : PublicParameter p) (index : Index p) (forsTree : ForsTreeIndex p)
    (leaf : ForsLeafIndex p) (secret : Digest p) : m (Digest p) :=
  tweakableHash p π publicSeed (.forsLeaf index forsTree leaf) (littleEndianBytes p.digestBytes secret)

/-- The root of a FORS tree an opening reaches. -/
def forsTreeRecover (publicSeed : PublicParameter p) (index : Index p) (forsTree : ForsTreeIndex p)
    (leaf : ForsLeafIndex p) (opening : ForsTreeOpening p) : m (Digest p) := do
  let value ← forsLeafHash p π publicSeed index forsTree leaf opening.secret
  foldPath p
    (fun level node ↦ tweakableHash p π publicSeed (.forsNode index forsTree (level + 1) node))
    leaf.val (fun level ↦ if h : level < p.forsTreeHeight then opening.path ⟨level, h⟩ else 0)
    p.forsTreeHeight value

/-- `T_k` of the roots: the FORS public key. -/
def forsPublicKey (publicSeed : PublicParameter p) (index : Index p)
    (roots : ForsTreeIndex p → Digest p) : m (Digest p) :=
  tweakableHash p π publicSeed (.forsRoots index) (digestsPayload p roots)

/-- The FORS public key an opening reaches at the digest's leaves. -/
def forsRecover (publicSeed : PublicParameter p) (index : Index p)
    (leaves : ForsTreeIndex p → ForsLeafIndex p) (opening : ForsTreeIndex p → ForsTreeOpening p) :
    m (Digest p) := do
  let roots ← sequenceFin fun forsTree ↦
    forsTreeRecover p π publicSeed index forsTree (leaves forsTree) (opening forsTree)
  forsPublicKey p π publicSeed index roots

/-- Digest call `i`, `D_i = H(R ‖ PK.seed ‖ PK.root ‖ M ‖ BE_32(i))`, untruncated. -/
def messageDigestCall (randomizer : Randomizer p) (publicSeed : PublicParameter p)
    (root : Digest p) (message : Message) (call : DigestCall p) : m HashOutput :=
  keccakHash π (littleEndianBytes p.digestBytes randomizer ++
    littleEndianBytes p.digestBytes publicSeed ++ littleEndianBytes p.digestBytes root ++
    littleEndianBytes 32 message ++ bigEndianBytes 4 (BitVec.ofNat 32 call.val))

/-- `H_msg(R, PK.seed, PK.root, M)`. -/
def messageDigest (publicKey : PublicKey p) (randomizer : Randomizer p) (message : Message) :
    m (MessageDigest p) := do
  let outputs ← sequenceFin fun call ↦
    messageDigestCall p π randomizer publicKey.publicSeed publicKey.root message call
  return truncateMessageDigest p outputs

/-- Layer `l`'s path, read as a function of the level. -/
def layerPath (signature : Signature p) (layer : Layer p) (level : ℕ) : Digest p :=
  if h : level < layerHeight p layer then (signature.layers layer).authenticationPath ⟨level, h⟩
  else 0

/-- The walk up the hypertree. -/
def verifyLayers (publicSeed : PublicParameter p) (index : Index p) (signature : Signature p) :
    ℕ → Digest p → m (Option (Digest p))
  | 0, _ => pure none
  | layersLeft + 1, message => do
      if hlayer : layersLeft < p.layerCount then
        let layer : Layer p := ⟨p.layerCount - 1 - layersLeft, by omega⟩
        let tree := treeOfIndex p layer index
        let leaf := leafOfIndex p layer index
        let some value ← otsLeaf p π publicSeed layer tree leaf message
            (signature.layers layer).counter (signature.layers layer).chainValues
          | return none
        let root ← treeFold p π publicSeed layer tree leaf (layerPath p signature layer)
          (layerHeight p layer) value
        if layersLeft = 0 then
          return some root
        else
          verifyLayers publicSeed index signature layersLeft root
      else
        pure none

/-- `Ver(pk, m, σ)`. -/
def verify (publicKey : PublicKey p) (message : Message) (signature : Signature p) : m Bool := do
  let digest ← messageDigest p π publicKey signature.randomizer message
  let index := digestIndex p digest
  let forsKey ← forsRecover p π publicKey.publicSeed index (digestForsLeaves p digest)
    signature.forsOpening
  let some root ← verifyLayers p π publicKey.publicSeed index signature p.layerCount forsKey
    | return false
  return decide (root = publicKey.root)

end Verification

namespace KeyGenerationAndSigning

open Verification
open HashSig.OverPermutation (sequenceFin keccakHash)
open LeanVM.Semantics (KeccakState)
open Sphincs.KeyGenerationAndSigning (keyDerivationInput)

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- What key generation takes. -/
structure ExpandedKey where
  /-- `SK.seed`. -/
  secretSeed : MasterSeed
  /-- `SK.prf`. -/
  secretPrfKey : HashOutput
  /-- `PK.seed`. -/
  publicSeed : PublicParameter p

/-- `SK.prf = H(leanSPHINCS ‖ SK.seed ‖ 1)`, then `PK.seed = Trunc(H(leanSPHINCS ‖ SK.seed ‖ 0))`. -/
def expandKey (secretSeed : SecretKey) : m (ExpandedKey p) := do
  let secretPrfKey ← keccakHash π (keyDerivationInput secretSeed 1)
  let publicSeedOutput ← keccakHash π (keyDerivationInput secretSeed 0)
  return ⟨secretSeed, secretPrfKey, truncateHash p publicSeedOutput⟩

/-- `PRF(PK.seed, SK.seed, ADRS)`. -/
def prf (key : ExpandedKey p) (domain : KeygenDomain p) : m (Digest p) :=
  addressedHash p π key.publicSeed (keygenDomainFields p domain) (littleEndianBytes 32 key.secretSeed)

/-- `PRF_msg(SK.prf, opt_rand, M')`. -/
def prfMessage (secretPrfKey : HashOutput) (optionalRandomness : Digest p) (message : Message) :
    m (Randomizer p) := do
  return truncateHash p (← keccakHash π (littleEndianBytes 32 secretPrfKey ++
    littleEndianBytes p.digestBytes optionalRandomness ++ framedMessage message))

/-- The starts of the chains of a one-time key. -/
def otsSecrets (key : ExpandedKey p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) : m (ChainIndex p → Digest p) :=
  sequenceFin fun chainIndex ↦ prf p π key (.oneTimeChain layer tree leaf chainIndex)

/-- The leaf of a one-time key from its secrets. -/
def otsPublicLeaf (key : ExpandedKey p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) : m (Digest p) := do
  let secrets ← otsSecrets p π key layer tree leaf
  let endpoints ← sequenceFin fun chainIndex ↦
    chainWalk p π key.publicSeed layer tree leaf chainIndex 0 (chainLength - 1) (secrets chainIndex)
  leafHash p π key.publicSeed layer tree leaf endpoints

/-- The encoding counters from `counter`, at most `attempts` of them. -/
def otsSignFrom (key : ExpandedKey p) (layer : Layer p) (tree : TreeIndex p)
    (leaf : TreeLeafIndex p) (message : Digest p) :
    ℕ → ℕ → m (Option (EncodingCounter p × (ChainIndex p → Digest p)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← encode p π key.publicSeed layer tree leaf message
          (BitVec.ofNat p.counterBits counter) with
      | some encoding => do
          let secrets ← otsSecrets p π key layer tree leaf
          let values ← sequenceFin fun chainIndex ↦
            chainWalk p π key.publicSeed layer tree leaf chainIndex 0 (encoding chainIndex).val
              (secrets chainIndex)
          return some (BitVec.ofNat p.counterBits counter, values)
      | none => otsSignFrom key layer tree leaf message attempts (counter + 1)

/-- The least admissible counter below `C_max`, then the opened chain values. -/
def otsSign (key : ExpandedKey p) (layer : Layer p) (tree : TreeIndex p) (leaf : TreeLeafIndex p)
    (message : Digest p) : m (Option (EncodingCounter p × (ChainIndex p → Digest p))) :=
  otsSignFrom p π key layer tree leaf message p.encodingAttemptLimit 0

/-- The levels of a tree of a layer, its leaves first. -/
def treeLevels (key : ExpandedKey p) (layer : Layer p) (tree : TreeIndex p) :
    m (List (List (Digest p))) := do
  let leaves ← (List.range (2 ^ layerHeight p layer)).mapM fun leaf ↦
    otsPublicLeaf p π key layer tree (leafOfNat p leaf)
  merkleLevels p
    (fun height nodeIndex ↦ tweakableHash p π key.publicSeed (.node layer tree height nodeIndex))
    leaves (layerHeight p layer)

/-- The secret of a FORS leaf. -/
def forsSecret (key : ExpandedKey p) (index : Index p) (forsTree : ForsTreeIndex p)
    (leaf : ForsLeafIndex p) : m (Digest p) :=
  prf p π key (.forsSecret index forsTree leaf)

/-- A FORS tree built once: its root and its opening at `leaf`. -/
def forsTreeOpen (key : ExpandedKey p) (index : Index p) (forsTree : ForsTreeIndex p)
    (leaf : ForsLeafIndex p) : m (Digest p × ForsTreeOpening p) := do
  let secrets ← (List.range (2 ^ p.forsTreeHeight)).mapM fun s ↦
    forsSecret p π key index forsTree (forsLeafOfNat p s)
  let leafHashes ← (List.range (2 ^ p.forsTreeHeight)).mapM fun s ↦
    forsLeafHash p π key.publicSeed index forsTree (forsLeafOfNat p s) (secrets.getD s 0)
  let levels ← merkleLevels p
    (fun height node ↦ tweakableHash p π key.publicSeed (.forsNode index forsTree height node))
    leafHashes p.forsTreeHeight
  return (levelNode p levels p.forsTreeHeight 0,
    ⟨secrets.getD leaf.val 0, fun z ↦ levelNode p levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩)

/-- Every tree of a FORS instance built once, then `T_k` of their roots. -/
def forsOpen (key : ExpandedKey p) (index : Index p) (leaves : ForsTreeIndex p → ForsLeafIndex p) :
    m (Digest p × (ForsTreeIndex p → ForsTreeOpening p)) := do
  let trees ← sequenceFin fun forsTree ↦ forsTreeOpen p π key index forsTree (leaves forsTree)
  let forsKey ← forsPublicKey p π key.publicSeed index fun forsTree ↦ (trees forsTree).1
  return (forsKey, fun forsTree ↦ (trees forsTree).2)

/-- The public key and the top tree's levels. -/
def keygenInternal (key : ExpandedKey p) : m (PublicKey p × List (List (Digest p))) := do
  let top ← treeLevels p π key (topLayer p) 0
  return (⟨key.publicSeed, levelNode p top (layerHeight p (topLayer p)) 0⟩, top)

/-- `Gen`. -/
def keygenFromSeed (secretSeed : SecretKey) : m (PublicKey p × SecretKey) := do
  let key ← expandKey p π secretSeed
  let (publicKey, _) ← keygenInternal p π key
  return (publicKey, secretSeed)

/-- Layer `l`'s one-time signature and the key's path, and the tree's root. -/
def signLayer (key : ExpandedKey p) (top : List (List (Digest p))) (index : Index p)
    (layer : Layer p) (message : Digest p) : m (Option (LayerSignature p layer × Digest p)) := do
  let tree := treeOfIndex p layer index
  let leaf := leafOfIndex p layer index
  let some (counter, values) ← otsSign p π key layer tree leaf message | return none
  let levels ← if layer = topLayer p then pure top else treeLevels p π key layer tree
  return some (⟨counter, values, fun z ↦ levelNode p levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩,
    levelNode p levels (layerHeight p layer) 0)

/-- The three layers' signatures, bottom first. -/
def layerSignatures (bottom : LayerSignature p 0) (middle : LayerSignature p 1)
    (top : LayerSignature p 2) : (layer : Layer p) → LayerSignature p layer
  | ⟨0, _⟩ => bottom
  | ⟨1, _⟩ => middle
  | ⟨2, _⟩ => top
  | ⟨_ + 3, h⟩ => absurd h (by change ¬ (_ + 3 < 3); omega)

/-- `slh_sign_internal`, deterministic. -/
def signWithExpandedKey (key : ExpandedKey p) (message : Message) : m (Option (Signature p)) := do
  let (publicKey, top) ← keygenInternal p π key
  let randomizer ← prfMessage p π key.secretPrfKey key.publicSeed message
  let digest ← messageDigest p π publicKey randomizer message
  let index := digestIndex p digest
  let (forsKey, forsOpening) ← forsOpen p π key index (digestForsLeaves p digest)
  let some (bottom, bottomRoot) ← signLayer p π key top index 0 forsKey | return none
  let some (middle, middleRoot) ← signLayer p π key top index 1 bottomRoot | return none
  let some (topSignature, _) ← signLayer p π key top index 2 middleRoot | return none
  return some ⟨randomizer, forsOpening, layerSignatures p bottom middle topSignature⟩

/-- `Sign`. -/
def sign (secretKey : SecretKey) (message : Message) : m (Option (Signature p)) := do
  let key ← expandKey p π secretKey
  signWithExpandedKey p π key message

end KeyGenerationAndSigning

/-! ## The scheme in the random-permutation model -/

/-- A transcript is valid when it has at most `N` requests. -/
abbrev WithinSignatureLimit (log : QueryLog (Message →ₒ Option (Signature p))) : Prop :=
  log.length ≤ p.signatureLimit

open Common Common.SufCma in
/-- **leanSPHINCS at the parameters `p`** in the generic SUF-CMA game over `π`. -/
noncomputable def sufCmaScheme :
    Scheme MasterSeed (PublicKey p) SecretKey Message (Option (Signature p)) (Forgery p) where
  sampleSeed := HashSig.sampleMasterSeed
  generateKeys := KeyGenerationAndSigning.keygenFromSeed p queryPermutation
  sign sk message := KeyGenerationAndSigning.sign p queryPermutation sk message
  verify pk forgery := Verification.verify p queryPermutation pk forgery.message forgery.signature
  winningCondition log forgery :=
    decide (WithinSignatureLimit p log ∧ ¬SignerReturnedForgery id log
        forgery.message forgery.signature)

end SphincsQuantumSecurity.Param

end
