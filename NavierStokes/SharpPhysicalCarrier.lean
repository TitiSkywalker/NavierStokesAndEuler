module
import NavierStokes.SharpPhysicalPhase
import Mathlib.MeasureTheory.Covering.Besicovitch
public import NavierStokes.SharpPhaseJetAlgebra
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhysicalCarrier
open Set Function
open ProblemStatement PhysicalGraphBounds SharpPhaseJetAlgebra SharpPhysicalPhase
open scoped ContDiff

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-- The manuscript's common Cartesian derivative cost for an oscillatory factor. -/
def derivativeCost (h : ℝ) : ℝ := 1 + 3*h/2

/-- The printed physical loss includes one derivative for potential recovery. -/
def physicalLoss (h : ℝ) (m : ℕ) : ℝ :=
  2*CoordinateAlgebra.A h + ((m:ℝ)+1)*derivativeCost h

end NavierStokes.SharpPhysicalCarrier
