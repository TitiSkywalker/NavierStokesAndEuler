module
public import NavierStokes.TrueConeLoop
public import NavierStokes.FlatPrimitivePaper
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import NavierStokes.ParametricRephase
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Compact loop data specified on a neighborhood of the closed parameter
set suffice for the loop construction and its uniform cone margin. -/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.TrueConeLoopPaper

open TrueConeLoop SmoothLoop LoopMoments LoopVariance ConeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end NavierStokes.TrueConeLoopPaper
