# What the bound depends on: hash length, scheme variants, multi-user, attacks

This note answers five questions about the proved bound
`Pr[forge] ≤ ((1566 √(q d') + 642 √q + 231 q^{7/4}/2^99 + 57·2^30) / 2^64)²` (`d' = min(d, q)`,
`README.md`): how it depends on the hash output length `n`, how it changes for the scheme
variants of sphincs.art (above all the signature lifetime `N`), what changes with many users,
which attacks match which term, what was actually improved in Lean, and (§6) what the branch
`lifetime-2pow29` proves at the lifetime `2^29`. The numbers come from
`analysis/variants.py` (exact binomial coverage rates, calibrated to PR 760's certified
`ρ = 1.4726` at leanSPHINCS's parameters). Every statement below is marked **proved** (a Lean
theorem of this repository or of the vendored PR 760), **computed** (a numerical consequence of
the proved closed forms, or of the attack estimates), or **conjectured** (the parameterized
bound outside its proved instance).

## 0. Anatomy of the bound

In amplitude (the square root of the forging probability), in units of `2^-64`, PR 760's QRPM
proof is a sum of three kinds of terms:

| term | coefficient | origin | scales with |
|---|---|---|---|
| `√(q d')` | `4.9` | the `h`-round events: every hidden `128`-bit target (chain values, Merkle nodes, FORS leaves, the hidden block of a sponge input), `6 · 2^-128 · 2d' · 2q` | `2^-n/2` |
| `√(q d')` | `1522` | **FORS coverage on the first `H_msg` call**: a fresh digest at an instance is covered with probability `ρ · 2^-128`; the direct QRPM proof pays it when call 0 of `H_msg` is fixed and the `2^16` index bits of call 1 are not, a union over them: `√(24 · 2^16 · ρ)` | `√ρ`, `2^lo/2`; **not** with `n` |
| `√(q d')` | `39` | the hiding hybrid | `2^-n/2` |
| `√q` | `642` | the encoding `Enc` events, `2 · 2^15 · 6q · 2^-128`, plus the capacity residual `q/2^111` | `2^-n/2` |
| `q^{7/4}` | `231 / 2^99` | the sponge's recorded-jump term (Keccak-f's `512`-bit capacity, `Tight.lean`) | the capacity only |
| constant | `57 · 2^30` | the floor: the signer's and verifier's own reads (`clsCap = (9·2^32 + 2709) N + 2710` classical calls), the `N²` randomizer pairs, the read error | `N` or `√N`, `2^-n/2` |

The QROM bound of the same PR (`Qrom.lean`, **proved**) has the same anatomy with the
coverage term at `√(6 (1 + ρ))` instead of `√(24 · 2^16 · ρ)`: there the two `H_msg` calls are one
oracle call, so there is no `2^16` loss:
`((5.86 √(q d') + q/2^55 + 257.3 √q + 1.818 · 2^32) / 2^64)²`.

The attacks of §4 have the shapes `√(q d') / 2^64` (Grover on a hash target) and
`√(ρ q d') / 2^64` (Grover on coverage), so the depth term is of the right shape, with the
constant `1566` against an attack constant of about `1` to `√ρ`.

## 1. The hash output length `n` (task a)

**The parameterized scheme** (`Param/Scheme.lean`, **proved to be leanSPHINCS at
`leanParams`**). `Params` has the digest size (`digestBytes`, `n = 8 · digestBytes`; the chains,
`v = 4 · digestBytes`, and the target sum follow), the counter and attempt limit, the three layer
heights, the FORS shape `k × a` and the lifetime. Every algorithm of the statement's leanSPHINCS
is written once over `p : Params` (`sufCmaScheme p`); `Param/Instance.lean` proves the
verifier, key generation and the signer at `leanParams` equal to the statement's (`verify_eq`,
`keygenFromSeed_eq`, `sign_eq`), up to the repackaging of the record types, with `rfl` for the
non-recursive pieces and induction plus case splits for the recursive ones. The game-level
transport along the repackaging (an adversary against `sufCmaScheme leanParams` is one against
the statement's scheme) is not formalized.

**The parameterized bound** (`Param/Bound.lean`): `paramEval p q d` is the anatomy above with the
hash-target terms at `2^-n/2`, the coverage term at `p`'s layout, FORS shape and lifetime
(`coverageRate p`, PR 760's mean price in units of `2^-128`; `loBits p`, the index bits the second
`H_msg` call holds, `0` for a one-call digest), and the capacity term unchanged:

```
paramEval p q d = (((43.9 √(q d') + 642 √q + 57·2^30) / 2^(n/2)
                   + √(24 · 2^lo · ρ) √(q d') / 2^64 + 231 q^{7/4} / 2^163)²
```

* **proved**: `paramEval leanParams q d ≤ sphincsSuperShape.eval q d` for every `q, d`
  (`paramEval_leanParams_le`, from `loBits leanParams = 16` and
  `coverageRate leanParams ≤ 1.4726`, the latter PR 760's kernel-checked `coverCert`), so at
  leanSPHINCS the parameterized bound is implied by the proved theorem;
* **conjectured** (`Conjecture`): `ParamQrpmSecure p (2^88)` for every `p` in the family
  `InFamily` (16 to 32 digest bytes, leanSPHINCS's code density, counter and attempt limit, a one-
  or two-call digest with every FORS leaf in the first call, a lifetime at most leanSPHINCS's). The
  proof would be PR 760's with the hash-target events at `2^-n` instead of `2^-128`; the constants
  held fixed (`642`, `57 · 2^30`) move by small factors inside the family, not in their scaling.
  Re-running PR 760's 319k-line proof generically was out of scope.

**What `n` buys** (**computed**, sequential crossover: the least `q` at which the bound, or the
attack, reaches `1/2`):

| `n` | lifetime | QRPM bound (`2^16` loss) | QRPM, one-call digest | QROM-shape bound | coverage attack | hash Grover |
|---|---|---|---|---|---|---|
| 128 | `2^30.14` | `2^52.9` | `2^57.9` | `2^60.9` | `2^63.2` | `2^63.5` |
| 128 | `2^28` | `2^58.0` | `2^58.0` | `2^61.3` | `2^79.3` | `2^63.5` |
| 160 | `2^30.14` | `2^52.9` | `2^60.9` | `2^61.9` | `2^63.2` | `2^79.5` |
| 160 | `2^28` | `2^68.9` | `2^73.9` | `2^77.0` | `2^79.3` | `2^79.5` |
| 192 | `2^28` | `2^69.0` | `2^77.0` | `2^78.0` | `2^79.3` | `2^95.5` |
| 256 | `2^28` | `2^69.0` | `2^77.0` | `2^78.0` | `2^79.3` | `2^127.5` |
| 256 | `2^24` | `2^88.1` | `2^96.1` | `2^97.1` | `2^98.4` | `2^127.5` |

The coverage term does not move with `n`, so at the full lifetime a longer hash buys nothing:
the bound stays at `2^52.9` (QRPM) or `2^60.9` (QROM shape) for every `n`, and the coverage
attack at `2^63.2` is the real limit. A longer hash pays only together with a shorter lifetime
(`N ≤ 2^28`: `ρ` drops to `3 · 10^-10`), where the coverage attack recedes to `2^79` and the
hash-target terms, now at `2^-n/2`, set the bound. At `n = 256` and `N = 2^24` the bound reaches
`2^88` against attacks at `2^98`, close to the `q ≤ 2^88` range of the theorem.

## 2. The scheme variants of sphincs.art and the lifetime (task b)

**Where the lifetime enters.** Only two places: the coverage rate `ρ(N)` (the mean over the load
`m ~ Bin(N, 2^-h)` of an instance of `(1 - (1 - 2^-a)^m)^k`, exact binomial in the script,
`coverageRate` in Lean) and the floor (the signer's reads and the randomizer pairs, proportional to
`N` and `√N`). The hash-target terms and the capacity term do not depend on `N`.

**The coverage rate against the lifetime**, leanSPHINCS's layout (`h = 26`, FORS `24 × 10`,
**computed**):

| `N` | `ρ` | coverage attack (sequential `q` to reach `1/2`) | QRPM coefficient `a` | QROM `a` |
|---|---|---|---|---|
| `2^24` | `1.0 · 10^-21` | `2^98.4` | 44 | 4.45 |
| `2^26` | `7.7 · 10^-17` | `2^90.3` | 44 | 4.45 |
| `2^28` | `3.2 · 10^-10` | `2^79.3` | 44 | 4.45 |
| `2^29` | `4.6 · 10^-6` | `2^72.4` | 47 | 4.45 |
| `2^30` | `0.28` | `2^64.4` | 713 | 4.78 |
| `2^30.14` (`N = 1.182 · 10^9`) | `1.50` | `2^63.2` | 1579 | 5.87 |
| `2^31` | `7.2 · 10^4` | `2^55.4` | `3.4 · 10^5` | 659 |

`ρ` is a cliff: it is negligible up to `2^29` and exceeds `1` at the proved lifetime, which is
exactly the largest `N` with `ρ ≤ 2` by the classical rule of sphincs.art (cover lifetime
`1.2 · 10^9`, reproduced by the script). Below the cliff the QRPM bound is coverage-free: its
sequential crossover is `2^58.0` (from `43.9 q + 641 √q`), the QROM-shape bound's `2^61.3`,
against the hash-target attack at `2^63.5`. So **halving the lifetime from the cliff** (to
`N ≤ 2^29`) **gains 5 bits in the QRPM bound and 0.4 bits in the QROM bound**; shortening it
further gains nothing more in the bound, only in the distance to the coverage attack. The signer
side gives the same answer: the coverage attack moves from `2^63.2` at the full lifetime to
`2^79` at `2^28` and `2^98` at `2^24`.

**The variants** (sphincs.art, `leanSPHINCS.tex`; the digest layout and `ρ` at each variant's
proved classical lifetime, **computed**):

| variant | `h` | digest bytes / `H_msg` calls | index bits in call 1 (`2^lo` loss) | `ρ` at `N` | QRPM `a` | QROM `a` |
|---|---|---|---|---|---|---|
| leanSPHINCS (`2^30`, layered 8+8+10, FORS 24×10) | 26 | 34 / 2 | 16 | 1.47 | 1566 | 5.85 |
| `2^24` layered 7+7+10, FORS 19×9 | 24 | 26 / 1 | 0 | 0.55 | 48 | 5.05 |
| `2^26` layered 7+7+10, FORS 23×9 | 24 | 30 / 1 | 0 | 0.43 | 47 | 4.92 |
| `2^28` layered 7+7+10, FORS 24×10 | 24 | 34 / 2 | 15 | 1.27 | 1044 | 5.69 |
| `2^32` layered 9+9+10, FORS 24×10 | 28 | 35 / 2 | 17 | 1.48 | 2204 | 5.86 |
| `2^24` one tree `h = 20`, FORS 24×10 | 20 | 33 / 2 | 8 | 0.64 | 107 | 5.14 |
| `2^28` one tree `h = 24`, FORS 24×10 | 24 | 33 / 2 | 8 | 1.27 | 132 | 5.69 |
| `2^30` one tree `h = 26`, FORS 24×10 | 26 | 34 / 2 | 16 | 1.43 | 1544 | 5.82 |

Two findings:

1. **A one-call digest removes the `2^16` loss of the direct QRPM proof.** The loss is the
   union over the index bits held by the second `H_msg` call. The `2^24` and `2^26` layered
   variants have `k · a + h = 171 + 24 = 195` and `207 + 24 = 231` bits, one `32`-byte call: the
   coverage term becomes `√(24 ρ)` and the depth coefficient drops from `1566` to `47`, i.e.
   `log2(1566/47) · 2 ≈ 10` bits of forging probability at every `(q, d)` where the depth term
   dominates. The one-tree variants with `h ≤ 24` keep only the leaf byte in call 1 (`lo = 8`,
   `a ≈ 107`–`132`); leanSPHINCS's `h = 26` puts `16` bits there. The QROM bound does not see
   the layout (`a = 4.9`–`5.9` throughout). This is the scheme-side counterpart of the open
   "route B" of PR 760's design notes (a joint cell for the two calls); changing the scheme is
   cheaper than changing the proof. The `k · a + h ≤ 256` condition is what `InFamily`'s
   `forsMessage_lt` and `calls_le` express.
2. **Every variant sits at its own coverage cliff.** sphincs.art picks each variant's lifetime as
   the largest `N` with `ρ ≤ 2`, so every variant has `ρ ≈ 0.4`–`1.5` at its lifetime and the
   coverage attack at `2^63`–`2^64` sequential calls, the same as leanSPHINCS. The lifetime
   gains of the previous paragraph are gains against *the proved lifetime of a given variant*, not
   between variants. The pruned one-tree keys (kept subtree `b` of `h = 24`) follow the same rule:
   cover lifetimes `3.0 · 10^8`, `2.2 · 10^7`, `4.3 · 10^5`, `8.5 · 10^3` at `b = 24, 20, 14, 8`
   (the paper's forest figures are 15–20 % higher, with its FORS replaced by a two-level WOTS
   forest).

**What else could change.** The attempt limit `2^32` enters the floor through the signer's
worst-case reads (`9 · 2^32` per signature); a smaller limit shrinks the floor, which only matters
for `q < 2^50`. Replacing Keccak-256 by SHA-256 or BLAKE2s changes the model (a random
permutation with a `512`-bit capacity is specific to Keccak; the capacity term and the sponge
lemmas would have to be redone for a compression function); the hash-target and coverage terms
would be the same.

## 3. Multi-user security (task c)

**Proved** (`Qrom.lean`, from PR 760's `Quantum.Qrom.Sphincs.Multi`): in the QROM, against `n`
users with at most `signatureLimit` requests each and `total ≤ 2^64` in all, an adversary with
`q ≤ 2^64` hash calls forges under some user's key with probability at most

```
0.51 n² / 2^128 + (((√6 √(1 + ρ) + 2) q + 257.3 √q + 909 √(1 + ρ) + 30) / 2^64)²
```

whenever `ρ` bounds the worst user's coverage rate (`rhoMaxQ n ≤ ρ / 2^128`), with PR 760's
certified values `ρ_max(n)` (`leanSphincsMultiUserQromSecurity_two_pow_10/20/32/40/64`):

| users `n` | `ρ_max` (certified) | QROM `a = √(6(1+ρ_max)) + 2` | bound crossover (sequential) | coverage attack on the worst user |
|---|---|---|---|---|
| 1 | 1.47 | 5.85 | `2^61.0` | `2^63.2` |
| `2^10` | 2.31 | 6.46 | `2^60.8` | `2^62.9` |
| `2^20` | 10.95 | 10.5 | `2^60.1` | `2^61.8` |
| `2^32` | 116.4 | 28.5 | `2^58.7` | `2^60.1` |
| `2^40` | 483.3 | 55.9 | `2^57.7` | `2^59.0` |
| `2^64` | 17861 | 329 | vacuous | `2^56.4` |

Three things change with many users, and only these:

1. **The coverage rate becomes the worst user's.** Among `n` keys that each signed `N`
   messages, the adversary attacks the one whose FORS instances happen to be most loaded;
   `ρ_max(n)` grows like the upper tail of the per-user rate (`2.3` at `2^10`, `116` at `2^32`).
   This costs `log2(ρ_max/ρ)` bits against the coverage attack: `3` bits at `2^20` users, `6.3` at
   `2^32`, `13.6` at `2^64`. The bound's depth coefficient follows `√(1 + ρ_max)`.
2. **A seed-collision term `0.51 n²/2^128`** (two users with the same `PK.seed`), the proof's
   union bound; it makes the bound vacuous at `n = 2^64` users. No attack matches it (§4).
3. **No multi-target gain on the hash targets.** Every hash target carries its user's `PK.seed`
   and its address in the tweak, so a Grover search over the targets of all users still tests one
   `(seed, address, x)` per call: the fraction of solutions stays `2^-128`, the attack
   `√(q d')/2^64` with `n` playing no role. This is why the hash-target terms (`4.9`, `39`, `642`,
   the floor) are the same as single-user: PR 760's multi-user proof is not `n ×` the single-user
   one.

**In the QRPM (not proved).** PR 760 has no multi-user QRPM theorem. Two routes:

* the generic one: `n` users are `n` single-user games, `Pr ≤ n ·` single-user with
  `q' = q + total · c_sign` (the other users' signers simulated with the adversary's calls); this
  loses `log2 n` bits and is what one gets without new proof work;
* the one PR 760's QROM proof takes, which would carry over to the QRPM with the same three
  changes: `ρ_max(n)` in place of `ρ` in the coverage term (`√(24 · 2^16 · ρ_max)`), the
  `n²/2^128` seed term, everything else unchanged. Expected: depth coefficient
  `4.9 + 1522 √(ρ_max/1.4726) + 39`, i.e. `2^-1` reached at `2^52.9 - log2(ρ_max/1.47)/2`
  sequential calls, `2^51.4` at `2^20` users, `2^49.7` at `2^32`.

## 4. Matching attacks (task d)

The forging probability of a concrete adversary with `q` calls in `d` rounds (`P = q/d` processors),
by regime, **computed**; `d' = min(d, q)`:

| attack | success | amplitude | matches |
|---|---|---|---|
| **Grover on a hash target**: a second preimage of any revealed `128`-bit value with its address (a chain value, an OTS leaf `T_v`, a Merkle node, a FORS leaf or node), then attach a subtree and route a message to it by grinding the randomizer (`2^26` values, `2^13` with Grover) | `q d' / 2^128` (`d'` Grover iterations on `P` processors, no multi-target gain: the address is in the tweak) | `√(q d') / 2^64` | the `4.9 + 39` depth term: shape exact, constant `44` vs `1` |
| **Grover on FORS coverage**: a pair `(R, m)` whose digest's `k` leaves at its instance are all opened by previous signatures | `ρ q d' / 2^128` | `√ρ √(q d') / 2^64` | the `1522` term (QRPM: shape exact, constant `√(24 · 2^16) = 1254` vs `1`) and the `√(6(1+ρ))` term (QROM: constant `√6 · √(1+1/ρ)` vs `1`) |
| **the same, at a shorter lifetime** | `ρ(N) q d' / 2^128` | | `ρ(N)` of §2; below `N = 2^29` the hash-target attack dominates |
| **the same, many users** | `ρ_max(n) q d' / 2^128` | | §3; `ρ_max` of PR 760's certificate |
| **hitting a revealed encoding**: a `(m', c)` whose `Enc` digest equals a revealed codeword (target-sum codewords dominate only themselves, so a forgery needs the same codeword at the same address) | `q d' / 2^128` | `√(q d') / 2^64` | the `642 √q` term is depth-independent: it matches this attack at `d = 1` (`642` vs `1`) and is below it for `d > 1`, where the depth term covers it |

The residual gaps, in bits of forging probability:

* **depth term**: `2 · log2(1566) = 21` bits at leanSPHINCS (the coverage half-cell constant
  `1254` accounts for `20.6` of them; `2 · log2(44) = 11` bits for a one-call-digest variant or
  below the coverage cliff); in the QROM `2 · log2(5.85/√ρ) = 5`;
* **the floor** `57 · 2^30`: the bound is at least `2^-56.3` for every adversary, at `q = 1`
  included, while the best attack with one call succeeds with about `2^-128`. The floor comes
  from the signer's and verifier's own reads of the permutation table and is an artifact of the
  recording argument. It dominates for `q < 2^50` (sequential) or `q d' < 2^100`;
* **the `q^{7/4}` capacity term**: no attack; a real attack on the `512`-bit capacity costs
  `2^256` (`2^171` with BHT) calls, far beyond `2^88`. It is the sponge lemma's recorded-jump
  accounting, as is the `q/2^55` of the QROM bound;
* **the seed term `0.51 n²/2^128`** (multi-user): no attack; two users sharing `PK.seed` do not
  share any revealed value, since the addresses differ.

In processors and depth (`q = P · D`, `ParallelQrpmSecure.processors`): the attacks and the bound
agree that `P` processors buy `√P` and depth `D` buys `D` in amplitude, i.e. a sequential Grover
with `D = 2^63.5` iterations, or `2^20` processors for `2^53.5` steps, forges with probability
`1/2`; the bound says `1/2` at `D = 2^52.9` sequential or `2^20` processors for `2^42.9` steps.

## 5. What was improved in Lean (task e)

**Proved, in this repository:**

* the tightened end statements (`Tight.lean`, `Proof.lean`): `q/2^25` replaced by
  `231 q^{7/4}/2^99` for `q ≤ 2^88`, and dropped for `q ≤ 2^64` (up to 7 bits at `q = 2^80`,
  `d = 1`; `README.md`);
* the depth-aware QROM end statement and the multi-user QROM end statement in this repository's
  style (`Qrom.lean`: `ParallelQromSecure`, `MultiUserQromSecure`, the instance theorems with the
  certified `ρ_max` at `2^10`, `2^20`, `2^32`, `2^40`, `2^64` users);
* the parameterized scheme (`Param/Scheme.lean`), its agreement with leanSPHINCS
  (`Param/Instance.lean`: verification, key generation, signing), the coverage rate as a Lean
  function of the parameters with its certified value at `leanParams`, the digest layout's
  `loBits`, the parameterized bound and its proved instance (`Param/Bound.lean`:
  `paramEval_leanParams_le`).

**Not improved, and why.** The constants that matter against the attacks (`1522`, the floor, the
coverage term's `2^16`) are not slack in PR 760's closed form; they are in its proof. Specifically:

* the `2^16` is the direct QRPM route's half-cell event; removing it in the proof is route B of
  PR 760's design notes (a joint cell for the two `H_msg` calls), open; removing it in the scheme
  is a one-call digest (§2);
* the lifetime is baked into the vendored proof (`Fin signatureLimit` streams, `clsCap`, the
  certificate `coverCert`), so a bound as a function of `N` is `paramEval`'s conjecture, not a
  theorem; its proved points are `N = 1,182,000,000` (main) and `N = 2^29` (the branch
  `lifetime-2pow29`, §6);
* a generic `n` is the same: the hash-target events are at `2^-128` throughout the 319k lines.

What a proof at a one-call-digest variant would give is in the tables above; the `Conjecture` of
`Param/Bound.lean` states it precisely. The shorter lifetime is proved on a branch (§6).

## 6. Proved at the lifetime `2^29` (branch `lifetime-2pow29`)

The branch (worktree `../SphincsQuantumSecurity-l29`, commits `9e0d4a8`, `15d247b`) is main with
`Sphincs.signatureLimit = 536870912 = 2^29` in `Statement/LeanSphincs.lean` and the vendored
proof rebuilt at that constant. What had to change in the proof:

* `quantum/Quantum/Sphincs/Coverage.lean`: `rhoCov := 461 / 100000000`; the certificate
  `coverCert` (the cut at load `120`, the `60`-term binomial expansion, the geometric tail) is
  unchanged and re-checked by the kernel at `N = 2^29`: the expected coverage price is
  `≤ 4.61 · 10^-6 · 2^-128` (the exact value is `4.603 · 10^-6`; at `1,182,000,000` it is
  `1.4726`, the cliff of §2);
* the two lemmas of PR 760 that spell out the rate's value (`Assembly/BoundValue.lean`,
  `Depth/TermsValue.lean`) take the new value; everything else of the `319k` lines is untouched,
  and PR 760's own closed form with `1566` still holds (it is an upper bound at any smaller
  rate);
* `SphincsQuantumSecurity/Lifetime.lean` redoes the closed form with the coverage amplitude at
  the new rate, `√(24 · 2^16 · 4.61 · 10^-6) = 2.69 ≤ 2.7` (`advBDcov_le_l29`, copies of
  `Depth/BoundValue.lean`'s chain with the one constant changed) and `Tight.lean`'s derivation:

  | statement | bound | range |
  |---|---|---|
  | `LeanSphincsParallelQrpmSecurityL29Super` | `((47 √(q d') + 642 √q + 231 q^{7/4}/2^99 + 57 · 2^30) / 2^64)²` | `q ≤ 2^88` |
  | `LeanSphincsParallelQrpmSecurityL29_64` | `((47 √(q d') + 642 √q + 57 · 2^30) / 2^64)²` | `q ≤ 2^64` |

  `47 = 4.899 + 2.7 + 39`. Where the depth term dominates this is `2 log2(1566/47) = 10.1` bits
  of forging probability: `2^-1` is reached at `2^56.9` sequential calls instead of `2^51.9`
  (the hash-target attack of §4 is at `2^63.5`; the coverage attack at this rate is at `2^72`,
  beyond it). The remaining gap to the attack is the hybrid's `39` and the floor. The floor
  `57 · 2^30` is kept from the full-lifetime derivation (its trial mass is proportional to the
  lifetime, so a smaller floor is available at `2^29`; it only matters for `q < 2^50` and is not
  derived);
* the multi-user coverage certificate (`quantum/Quantum/Qrom/Sphincs/Multi/CovMaxTab.lean`:
  `eHat`, `fHat`, `tHat`, `etaHat`, the dyadic tables `aTab`, `gTab`, `bTab`, the parameter
  sets `covTable`) is regenerated at `2^29` by `analysis/covmax_cert.py` (an exact-rational
  reimplementation of PR 760's `CovParam.kapExpr`/`betExpr`, searching the cut `k0` and the rate
  `λ` per user count) and re-checked by the kernel; the closed multi-user bounds of PR 760's
  `Multi/BoundValue.lean` are restated at the new rates:

  | users `n` | `ρ_max` at `2^29` (certified) | at `1,182,000,000` | QROM `a` | closed bound (users, calls) |
  |---|---|---|---|---|
  | 1 | `4.61 · 10^-6` | 1.4726 | 4.45 | |
  | `2^10` | 0.00681 | 2.31 | 4.46 | |
  | `2^20` | 0.01358 | 10.95 | 4.47 | `2^-43` at `(2^20, 2^40)`, was `2^-41` |
  | `2^32` | 0.02176 | 116.4 | 4.48 | `2^-63` at `(2^32, 2^30)`, was `2^-58` |
  | `2^40` | 0.03542 | 483.3 | 4.49 | `2^-23` at `(2^40, 2^50)`, was `2^-16` |
  | `2^48` | 0.149 | 1791 | 4.63 | |
  | `2^56` | 0.6003 | 6059 | 5.10 | |
  | `2^64` | 2.135 | 17861 | 6.34 | vacuous (seed term) |

  At this lifetime the worst user's rate stays below `1` up to `2^56` users: the multi-user
  QROM bound is the single-user one (`a ≈ 4.5`) up to `2^48` users, and the seed term
  `0.51 n²/2^128` is the only multi-user loss. `Qrom.lean` on the branch states
  `LeanSphincsMultiUserQromSecurity` at these rates.

The branch's root file pins all of this (the two L29 statements, the multi-user statements,
`signatureLimit_eq`) to Lean's three axioms. The branch is the lifetime point `N = 2^29` of
`Param/Bound.lean`'s `Conjecture`: the parameterized bound at `(leanParams with lifetime 2^29)`
is `paramEval` with `coverageRate ≤ 4.61 · 10^-6`, and the proved statement matches it (the
branch's `coverageRate_leanParams_le_l29`).
