module
public import NavierStokes.R3.ProblemStatement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import NavierStokes.ProblemStatement
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Fourier test expressions used in pressure recovery -/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.Comparison

open ProblemStatement

abbrev ComplexTest := SchwartzMap Space ℂ

def rieszSymbol (i j : Fin 3) (ξ : Space) : ℝ :=
  -(ξ i * ξ j) / ‖ξ‖ ^ 2

def rieszTest (i j : Fin 3) (ψ : ComplexTest) : Space → ℂ :=
  FourierTransform.fourierInv (fun ξ : Space =>
    (rieszSymbol i j ξ : ℂ) * (FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ)

def pressurePair (i j : Fin 3) (g : Space → ℝ) (ψ : ComplexTest) : ℂ :=
  ∫ x : Space, (g x : ℂ) * rieszTest i j ψ x

def fourierHNormSq (s : ℕ) (ψ : ComplexTest) : ℝ :=
  ∫ ξ : Space, (1 + ‖ξ‖ ^ 2) ^ s * ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2

end NavierStokesR3.Comparison
