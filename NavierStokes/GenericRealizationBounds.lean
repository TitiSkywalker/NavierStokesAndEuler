module
import NavierStokes.DiagonalResidual
public import NavierStokes.MixedDiagonalSchedule
import NavierStokes.CutStageEstimates
import NavierStokes.ResidualStability
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Quantitative bounds for general diagonal realizations

The base is retained without a cutoff. The positive corrections are actual
locally finite cutoff sums. Logarithmic losses are absorbed at each fixed
stage, while the resulting power loss is independent of the stage.
-/

noncomputable section

namespace NavierStokes.GenericRealizationBounds

open Set Filter DiagonalResidual
open scoped Topology ContDiff BigOperators

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The uncut base plus the actual positive cutoff series. -/
def realized (a : ℕ → ℝ) (q : E → ℝ) (base : E → V) (A : ℕ → E → V) : E → V :=
  fun x => base x + SolenoidalDiagonal.potentialSum a q
    (CutStageEstimates.positiveStages A) x

/-- The corresponding finite approximation, including exactly stages `1,…,J`. -/
def stage (base : E → V) (A : ℕ → E → V) (J : ℕ) : E → V :=
  fun x => base x + DiagonalJetBounds.uncutPrefix
    (CutStageEstimates.positiveStages A) (J + 1) x

end NavierStokes.GenericRealizationBounds
