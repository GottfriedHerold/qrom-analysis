module

public import SphincsQuantumSecurity.Param.Scheme

/-!
# leanSPHINCS's parameters

`leanParams`: 16-byte digests, target sum 128, 4-byte counters, `2^32` attempts, layer heights
`8, 8, 10`, FORS `24 × 10`, limit `2^29 = 536,870,912` (this branch). `Instance.lean` checks that the parameterized
scheme at `leanParams` is the statement's leanSPHINCS.
-/

@[expose] public section

namespace SphincsQuantumSecurity.Param

/-- **leanSPHINCS's parameters.** -/
def leanParams : Params where
  digestBytes := 16
  targetSum := 128
  counterBytes := 4
  encodingAttemptLimit := 2 ^ 32
  lowerHeight := 8
  topHeight := 10
  forsTreeCount := 24
  forsTreeHeight := 10
  signatureLimit := 536870912
  lower_le_top := by decide

end SphincsQuantumSecurity.Param

end
