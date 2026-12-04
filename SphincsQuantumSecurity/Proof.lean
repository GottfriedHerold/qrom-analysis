module

public import SphincsQuantumSecurity.EndStatement
public import Quantum.Sphincs.Assembly.Depth.BoundValue

@[expose] public section

/-!
# The proof

leanVM PR 760's `Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security` is the parallel
quantum SUF-CMA theorem for the statement's leanSPHINCS over `keccakStateEquiv` with the bound
`sphincsQrpmDepthBound q d`, and `sphincsQrpmDepthBound_le` is its closed form for `q ≤ 2^88`:
`((1566 √(q · min(d, q)) + q / 2^25 + 641 √q + 57 · 2^30) / 2^64)²`. That closed form is
`sphincsBoundShape.eval q d`, so the two theorems give the end statement through
`ParallelQrpmSecure.of_quantumStronglyUnforgeablePar`.
-/

open scoped ENNReal
open Quantum.Sphincs.Assembly

namespace SphincsQuantumSecurity

/-- PR 760's closed form is the bound shape at its constants. -/
theorem sphincsQrpmDepthBound_le_eval {q d : ℕ} (hq : q ≤ sphincsCallRange) :
    sphincsQrpmDepthBound q d ≤ sphincsBoundShape.eval q d :=
  (sphincsQrpmDepthBound_le hq).trans <| le_of_eq <| by
    unfold BoundShape.eval sphincsBoundShape
    congr 1
    ring

/-- **leanSPHINCS is quantum SUF-CMA secure in the random-permutation model against parallel
adversaries**: at most `q ≤ 2^88` permutation calls in at most `d` rounds and at most
`signatureLimit` signing requests forge with probability at most
`((1566 √(q · min(d, q)) + q / 2^25 + 641 √q + 57 · 2^30) / 2^64)²`. -/
theorem leanSphincsParallelQrpmSecurity : LeanSphincsParallelQrpmSecurity :=
  ParallelQrpmSecure.of_quantumStronglyUnforgeablePar leanSphincs_qrpm_depth_security
    fun _ _ hq ↦ sphincsQrpmDepthBound_le_eval hq

/-- The theorems, proved. -/
theorem theorems : Theorems := ⟨leanSphincsParallelQrpmSecurity⟩

end SphincsQuantumSecurity

end
