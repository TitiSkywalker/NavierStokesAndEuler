module
public import NavierStokes.R3.CompactEnergy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.ScalarEnergyBound
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Spatial Cauchy--Schwarz for the force work

The integrals use ordinary Euclidean volume. Square integrability supplies
the two finite L² norms appearing in the bound.
-/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement

end NavierStokesR3.CompactEnergy
