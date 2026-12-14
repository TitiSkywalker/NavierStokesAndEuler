module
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
# Spatial and temporal bounds in terms of the physical similarity scale

A bound on the similarity radius, together with a small physical scale,
forces the spacetime point to approach the singular point `(1, 0)`.
-/

noncomputable section

namespace NavierStokes.LocalScaleGeometry

open PhysicalWaveSum (physicalQ)

end NavierStokes.LocalScaleGeometry
