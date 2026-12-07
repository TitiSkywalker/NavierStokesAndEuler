module

public import NavierStokes.AxisOperators
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Inserting undifferentiated factors inside the regular radial inverse. -/

noncomputable section

namespace NavierStokes.AxisInverseFactors

open Finset Finset.Nat Set AxisWeightEstimates AxisCoefficientSpace AxisOperators
open scoped BigOperators Topology BoundedContinuousFunction

local instance (I : Window) (ε : ℝ) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
local instance (I : Window) (ε : ℝ) : NormedSpace ℝ (AxisSpace I ε) := inferInstance

def degreeMultiplier (r n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) + r - 1)

@[simp] theorem degreeMultiplier_zero (r : ℕ) : degreeMultiplier r 0 = 0 := by
  simp [degreeMultiplier]

@[simp] theorem degreeMultiplier_succ (r n : ℕ) :
    degreeMultiplier r (n+1) = radialDivisor r n := by
  simp only [degreeMultiplier, radialDivisor, Nat.cast_add, Nat.cast_one]
  ring

end NavierStokes.AxisInverseFactors
