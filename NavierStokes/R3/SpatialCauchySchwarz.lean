module

public import NavierStokes.R3.CompactEnergy
public import Mathlib.MeasureTheory.Function.L2Space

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
open scoped InnerProductSpace

open NavierStokes.ProblemStatement

end NavierStokesR3.CompactEnergy
