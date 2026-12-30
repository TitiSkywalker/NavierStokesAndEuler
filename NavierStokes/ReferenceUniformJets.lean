module
public import NavierStokes.TransitionRamp
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Topology.MetricSpace.Contracting
public import NavierStokes.AxisEvaluationAlgebra
public import NavierStokes.MomentRepair
public import NavierStokes.ParametricKernelBounds
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Uniform parameter jets of the actual reference continuation -/

noncomputable section

namespace NavierStokes.ReferenceUniformJets

open Set Filter MeasureTheory ProfileHistories ReferencePath
open scoped Topology ContDiff

section NaturalReference

open NaturalProfile NaturalAxisCoefficients TransitionRamp

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

end NaturalReference

end NavierStokes.ReferenceUniformJets
