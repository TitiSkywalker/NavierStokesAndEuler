import NavierStokes.LocalPhysicalCopyBounds
import NavierStokes.SharpPhaseJetAlgebra

noncomputable section
namespace NavierStokes.SharpGeometricModeJets
open Set Function Filter LocalPhysicalCopyBounds
open scoped ContDiff Topology BigOperators

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

end NavierStokes.SharpGeometricModeJets
