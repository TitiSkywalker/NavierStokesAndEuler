module

public import NavierStokes.GenericRealization
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import NavierStokes.DirectAngularDiagonal
public import NavierStokes.MixedPeriodicAssembly

@[expose] public section

noncomputable section

namespace NavierStokes.GenericSolenoidalRealization

open Set Filter ProblemStatement
open scoped Topology ContDiff BigOperators

/-- Literal curl-after-cutoff realization, with a separate uncut base. -/
def velocity (a : ℕ → ℝ) (q : SpaceTime → ℝ) (u0 : VelocityField)
    (A B : ℕ → VelocityField) : VelocityField :=
  fun w => u0 w + SolenoidalDiagonal.velocitySum a q A w +
    SolenoidalDiagonal.potentialSum a q B w

/-- The manuscript's sum starts at stage one; the base is left uncut. -/
def positiveVelocity (a : ℕ → ℝ) (q : SpaceTime → ℝ) (u0 : VelocityField)
    (A B : ℕ → VelocityField) : VelocityField :=
  velocity a q u0 (CutStageEstimates.positiveStages A) (CutStageEstimates.positiveStages B)

end NavierStokes.GenericSolenoidalRealization
