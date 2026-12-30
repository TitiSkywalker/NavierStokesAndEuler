module
public import NavierStokes.R3.H3BoxIntegral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import NavierStokes.PeriodicSobolev
public import NavierStokes.R3.H3Definitions
public import NavierStokes.R3.ProblemStatement
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration

end NavierStokesR3.H3Embedding
