module
public import NavierStokes.WithinJointODE
public import NavierStokes.CommonCoverSolve
public import NavierStokes.CommonCoverClass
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
public import NavierStokes.SimilarityHomogeneity
public import NavierStokes.UniformCone
public import NavierStokes.ViscousPropagator
public import NavierStokes.WeightedODEJets
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Common-torus inverse at a one-sided slow endpoint

All inputs have genuine joint within regularity on the slow domain. The
actual copy and common-torus solves inherit it; an open continuation of the
source is not required.
-/

noncomputable section

namespace NavierStokes.CommonCoverSolve.LinearData

open Set Filter Function
open scoped Topology ContDiff
open TorusInverse

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ} (d : LinearData P V E) (g : Geometry) (hab : a ≤ b)
  {U : Set P} (hU : Convex ℝ U) (hu : UniqueDiffOn ℝ U)
  (hA : ContDiffOn ℝ ∞ d.coefficient (U ×ˢ univ))
  (hB : ContDiffOn ℝ ∞ d.forcingMap (U ×ˢ univ))
  (hf : ContDiffOn ℝ ∞ d.source (U ×ˢ univ))

include hU hu hA hB hf

end NavierStokes.CommonCoverSolve.LinearData
