module

public import SphincsQuantumSecurity.Game
public import SphincsQuantumSecurity.Bound
public import SphincsQuantumSecurity.EndStatement
public import SphincsQuantumSecurity.Tight
public import SphincsQuantumSecurity.Proof

/-!
# leanSPHINCS against parallel quantum adversaries in the random-permutation model

The end statement is `SphincsQuantumSecurity.LeanSphincsParallelQrpmSecurity`
(`SphincsQuantumSecurity/EndStatement.lean`), proved by
`SphincsQuantumSecurity.leanSphincsParallelQrpmSecurity` (`SphincsQuantumSecurity/Proof.lean`)
from leanVM PR 760's vendored proofs. Everything below depends on Lean's three axioms only;
the checks fail the build otherwise.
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
