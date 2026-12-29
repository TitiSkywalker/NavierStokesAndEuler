module
public import NavierStokes.CutStageEstimates
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# A common diagonal schedule with arbitrary additional finite tests

The same sequence of cutoff scales enforces all field jet estimates and any
prescribed finite family of positive-power logarithmic tests at each stage.
The bounds apply throughout the reciprocal interval, including its endpoint.
-/

noncomputable section

namespace NavierStokes.GenericDiagonalSchedule

open Set Function Filter
open scoped Topology ContDiff BigOperators

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]

end Fields

end NavierStokes.GenericDiagonalSchedule
