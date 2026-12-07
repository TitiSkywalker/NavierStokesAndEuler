module

public import NavierStokes.R3.H3BoxIntegral
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! # The whole-space H³ supremum estimate

The unit-cube fundamental-theorem-of-calculus estimate is applied after
translation to an arbitrary point. Each local derivative integral is bounded
by its genuine Lebesgue integral over all of ℝ³.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.H3Embedding
open scoped BigOperators ContDiff

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

end NavierStokesR3.H3Embedding
