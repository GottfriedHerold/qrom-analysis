module

public import Quantum.Model

@[expose] public section

/-!
# The permutation a port of the oracle applies

Copied from leanVM PR 760, `formal/quantum/Quantum/Classical.lean` (commit 0042b0f7): the one
definition the parallel game's fidelity lemmas use (`Quantum.SufCma.parPermEquiv`,
`run₂_challenged_permRound`). The rest of that file (the QRPM on classical programs is the
lazily sampled classical random-permutation model) is a proof step, not part of the statement,
and is not copied.
-/

namespace Quantum

variable {S : Type} [Fintype S] [DecidableEq S] [AddCommGroup S]

/-- The permutation a port of the oracle of `φ` adds into the response register. -/
def portPerm (φ : Equiv.Perm S) : PermutationPort → Equiv.Perm S
  | .forward => φ
  | .inverse => φ.symm

end Quantum

end
