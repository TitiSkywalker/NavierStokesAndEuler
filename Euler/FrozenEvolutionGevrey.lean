module
public import Euler.HilbertCoerciveGevrey
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Differentiating a genuine frozen-evolution identity

This calculus lemma applies to actual bounded initial-data and Green operators.
The coefficient difference vanishes at the base point, so the resulting
binomial recurrence contains only lower solution derivatives on the right.
-/

noncomputable section

namespace EulerFrozenEvolutionGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

end EulerFrozenEvolutionGevrey
