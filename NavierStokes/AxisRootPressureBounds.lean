module
public import NavierStokes.NaturalAxisRange
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Pressure-scaled positivity at the actual natural-axis root -/

noncomputable section

namespace NavierStokes.AxisRootPressureBounds

open Set NaturalAxisData

end NavierStokes.AxisRootPressureBounds
