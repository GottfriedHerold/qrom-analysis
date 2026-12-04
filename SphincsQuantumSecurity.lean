module

public import SphincsQuantumSecurity.Game
public import SphincsQuantumSecurity.Bound
public import SphincsQuantumSecurity.EndStatement

/-!
# leanSPHINCS against parallel quantum adversaries in the random-permutation model

The end statement is `SphincsQuantumSecurity.LeanSphincsParallelQrpmSecurity`
(`SphincsQuantumSecurity/EndStatement.lean`), to be proved as the field of
`SphincsQuantumSecurity.Theorems`. The lemmas proved here depend on Lean's three axioms only.
-/

/-- info: 'SphincsQuantumSecurity.callsAtMost_of_width' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.callsAtMost_of_width

/-- info: 'SphincsQuantumSecurity.BoundShape.eval_le_evalPD' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.BoundShape.eval_le_evalPD

/-- info: 'SphincsQuantumSecurity.ParallelQrpmSecure.processors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SphincsQuantumSecurity.ParallelQrpmSecure.processors
