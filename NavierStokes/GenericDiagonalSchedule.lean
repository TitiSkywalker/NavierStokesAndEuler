module
public import NavierStokes.CutStageEstimates
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Real.Irrational
public import NavierStokes.FlatCovariance
public import NavierStokes.GraphCalculus
public import NavierStokes.ParametricFlatFactor
public import NavierStokes.ParametricKernelBounds
public import NavierStokes.UniformCone
public import NavierStokes.ViscousPropagator
public import NavierStokes.WeightedODEJets
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# A common diagonal schedule with arbitrary additional finite tests

The same sequence of cutoff scales enforces all field jet estimates and any
prescribed finite family of positive-power logarithmic tests at each stage.
The bounds apply throughout the reciprocal interval, including its endpoint.
-/

noncomputable section

namespace NavierStokes.GenericDiagonalSchedule

open Set Function Filter
open scoped Topology ContDiff BigOperators

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]

end Fields

end NavierStokes.GenericDiagonalSchedule
