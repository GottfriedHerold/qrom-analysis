module

public import SphincsQuantumSecurity.Game
public import SphincsQuantumSecurity.Bound
public import SphincsQuantumSecurity.EndStatement
public import SphincsQuantumSecurity.Tight
public import SphincsQuantumSecurity.Proof
public import SphincsQuantumSecurity.Qrom
public import SphincsQuantumSecurity.Param.Scheme
public import SphincsQuantumSecurity.Param.LeanParams
public import SphincsQuantumSecurity.Param.Instance
public import SphincsQuantumSecurity.Param.Bound
public import SphincsQuantumSecurity.Lifetime

/-!
# leanSPHINCS against parallel quantum adversaries in the random-permutation model

The end statement is `SphincsQuantumSecurity.LeanSphincsParallelQrpmSecurity`
(`SphincsQuantumSecurity/EndStatement.lean`), proved by
`SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity` (`SphincsQuantumSecurity/Proof.lean`)
from leanVM PR 760's vendored proofs. `Qrom.lean` restates PR 760's QROM theorems (the
depth-aware single-user bound and the multi-user bound) in the same style; `Param/` is the
scheme over its parameters (hash output length, digest layout, FORS shape, lifetime), its agreement
with leanSPHINCS at `leanParams`, and the parameterized bound with its proved instance. Everything
below depends on Lean's three axioms only; the checks fail the build otherwise.
-/

/-- info: 'SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity

/-- info: 'SphincsQuantumSecurity.leanSphincsParallelQrpmSecuritySuper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.leanSphincsParallelQrpmSecuritySuper

/-- info: 'SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity64

/-- info: 'SphincsQuantumSecurity.theorems' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.theorems

/-- info: 'SphincsQuantumSecurity.ParallelQrpmSecure.processors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.ParallelQrpmSecure.processors

/-- info: 'SphincsQuantumSecurity.callsAtMost_of_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.callsAtMost_of_width

/-! ## The QROM statements (`Qrom.lean`) -/

/-- info: 'SphincsQuantumSecurity.Qrom.leanSphincsParallelQromSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Qrom.leanSphincsParallelQromSecurity

/-- info: 'SphincsQuantumSecurity.Qrom.leanSphincsMultiUserQromSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Qrom.leanSphincsMultiUserQromSecurity

/-- info: 'SphincsQuantumSecurity.Qrom.leanSphincsMultiUserQromSecurity_two_pow_32' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Qrom.leanSphincsMultiUserQromSecurity_two_pow_32

/-! ## The parameterized scheme and bound (`Param/`) -/

/-- info: 'SphincsQuantumSecurity.Param.verify_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.verify_eq

/-- info: 'SphincsQuantumSecurity.Param.keygenFromSeed_eq' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.keygenFromSeed_eq

/-- info: 'SphincsQuantumSecurity.Param.sign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.sign_eq

/-- info: 'SphincsQuantumSecurity.Param.coverageRate_leanParams_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.coverageRate_leanParams_le

/-- info: 'SphincsQuantumSecurity.Param.paramEval_leanParams_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.paramEval_leanParams_le

/-- info: 'SphincsQuantumSecurity.Param.inFamily_leanParams' depends on axioms:
[propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Param.inFamily_leanParams

/-! ## The lifetime `2^29` (`Lifetime.lean`, this branch) -/

/-- info: 'SphincsQuantumSecurity.Lifetime.leanSphincsParallelQrpmSecurityL29Super' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Lifetime.leanSphincsParallelQrpmSecurityL29Super

/-- info: 'SphincsQuantumSecurity.Lifetime.leanSphincsParallelQrpmSecurityL29_64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Lifetime.leanSphincsParallelQrpmSecurityL29_64

/-- info: 'SphincsQuantumSecurity.Lifetime.signatureLimit_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.Lifetime.signatureLimit_eq
