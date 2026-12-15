module
public import NavierStokes.GenericSolenoidalRealization
public import NavierStokes.GenericRealization
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.GenericDifferentialPolynomial

open Set Filter DiagonalResidual
open scoped Topology ContDiff

variable {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

end NavierStokes.GenericDifferentialPolynomial

namespace NavierStokes.GenericSolenoidalRealization

open Set Filter ProblemStatement DiagonalResidual GenericRealizationBounds GenericDifferentialPolynomial
open scoped Topology ContDiff BigOperators

def positiveStage (u0 : VelocityField) (A B : ℕ → VelocityField) (J : ℕ) : VelocityField :=
  fun w => u0 w + MixedDiagonalResidual.uncutVelocity
    (CutStageEstimates.positiveStages A) (CutStageEstimates.positiveStages B) J w

end NavierStokes.GenericSolenoidalRealization
