module
public import NavierStokes.AxisJointAnalytic
public import NavierStokes.NaturalEntrance
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.Contracting
public import NavierStokes.AxisAnalyticRadialSeries
public import NavierStokes.AxisEvaluationAlgebra
public import NavierStokes.HolomorphicFamilyAnalytic
public import NavierStokes.ParametricKernelBounds
public import NavierStokes.ProfileHistories
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Joint analyticity of the constructed natural-axis solution

The coefficient witness retained by `CoefficientProfile` identifies the actual
nonlinear solution with convergent analytic radial sums. Its pressure integral
identifies the same analytic primitive, so no analyticity of the output is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.NaturalEntrance

open AxisCoefficientSpace NaturalProfile NaturalAxisBridge NaturalAxisCoefficients

end NavierStokes.NaturalEntrance
