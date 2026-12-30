module
public import NavierStokes.AxisOperators
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Inserting undifferentiated factors inside the regular radial inverse. -/

noncomputable section

namespace NavierStokes.AxisInverseFactors

open Finset Finset.Nat Set AxisWeightEstimates AxisCoefficientSpace AxisOperators
open scoped BigOperators Topology BoundedContinuousFunction

private local instance (I : Window) (ε : ℝ) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
private local instance (I : Window) (ε : ℝ) : NormedSpace ℝ (AxisSpace I ε) := inferInstance

def degreeMultiplier (r n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + r - 1)

@[simp] theorem degreeMultiplier_zero (r : ℕ) : degreeMultiplier r 0 = 0 := by
  simp [degreeMultiplier]

@[simp] theorem degreeMultiplier_succ (r n : ℕ) :
    degreeMultiplier r (n+1) = radialDivisor r n := by
  simp only [degreeMultiplier, radialDivisor, Nat.cast_add, Nat.cast_one]
  ring

end NavierStokes.AxisInverseFactors
