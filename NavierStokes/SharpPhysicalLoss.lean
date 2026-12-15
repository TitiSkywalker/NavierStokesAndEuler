module
import Mathlib.MeasureTheory.Covering.Besicovitch
import NavierStokes.SharpPhysicalCarrier
import NavierStokes.SharpPhysicalPhase
import NavierStokes.SharpGraphBounds
import NavierStokes.SharpPhaseJetAlgebra
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhysicalLoss
open Set Function
open ProblemStatement PhysicalGraphBounds SharpPhysicalPhase SharpPhysicalCarrier
open scoped ContDiff

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

end NavierStokes.SharpPhysicalLoss
