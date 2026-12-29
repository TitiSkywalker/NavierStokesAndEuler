module
public import NavierStokes.UniformQuadraticBranch
public import NavierStokes.ClosedIntervalMomentRepair
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.ParameterizedMomentRepair

open Set
open scoped ContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open ClosedIntervalCk ClosedIntervalMomentRepair

end NavierStokes.ParameterizedMomentRepair
