module
public import NavierStokes.PhysicalGraphBounds
import Mathlib.MeasureTheory.Covering.Besicovitch
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhaseJetAlgebra
open scoped ContDiff BigOperators
open NavierStokes.PhysicalGraphBounds

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end NavierStokes.SharpPhaseJetAlgebra
