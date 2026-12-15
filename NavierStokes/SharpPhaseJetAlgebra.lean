import NavierStokes.PhysicalGraphBounds

noncomputable section
namespace NavierStokes.SharpPhaseJetAlgebra
open scoped ContDiff BigOperators
open NavierStokes.PhysicalGraphBounds

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end NavierStokes.SharpPhaseJetAlgebra
