module
public import NavierStokes.SquaredPartition
public import NavierStokes.LabelCountingFinite
public import NavierStokes.PhysicalWaveSum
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
# Quantitative counts of slow-grid labels

The boxes here use the actual normalized spacing `S_n⁻³` and the actual
`SlotColoring.Label` indices. The radius factor is arbitrary and fixed, so
the counting bounds include every fixed-factor enlargement.
-/

noncomputable section

namespace NavierStokes.LabelCounting

open Set
open scoped BigOperators
open SlotColoring SquaredPartition

end NavierStokes.LabelCounting
