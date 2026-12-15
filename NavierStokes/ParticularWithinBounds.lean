module
public import NavierStokes.WithinJointODE
public import NavierStokes.ParticularWaveBounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Real.Irrational
public import NavierStokes.CurlGeometry
public import NavierStokes.FlatZeroExtension
public import NavierStokes.Flatness
public import NavierStokes.GraphCalculus
public import NavierStokes.HarmonicFields
public import NavierStokes.LocalAxisymmetricResidual
public import NavierStokes.MeanResidual
public import NavierStokes.ParametricFlatFactor
public import NavierStokes.ParametricKernelBounds
public import NavierStokes.ResidualCalculus
public import NavierStokes.ResidualRegularity
public import NavierStokes.ResidualStability
public import NavierStokes.SignedCovariance
public import NavierStokes.SimilarityHomogeneity
public import NavierStokes.UniformCone
public import NavierStokes.WeightedODEJets
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # The particular inverse estimate at closed slow and pulse endpoints -/

noncomputable section

namespace NavierStokes.ParticularWaveBounds

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace
open PrimaryPulseBounds

variable {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end NavierStokes.ParticularWaveBounds
