module
public import NavierStokes.R3.WholeSpaceUniqueness
public import NavierStokes.R3CompactCandidate
public import NavierStokes.ComparatorR3Bridge
public import Mathlib
public import NavierStokes.CandidateFromLimits
public import NavierStokes.CylindricalResidual
public import NavierStokes.LocalAxisymmetricResidual
public import NavierStokes.R3.CompactComparisonBounds
public import NavierStokes.R3.CompactForceBound
public import NavierStokes.R3.ComparisonGronwall
public import NavierStokes.R3.ComparisonYoung
public import NavierStokes.R3.FourierConvolution
public import NavierStokes.R3.GaussianMoments
public import NavierStokes.R3.HarmonicTestFunctionals
public import NavierStokes.R3.HeatKernelFubini
public import NavierStokes.R3.HilbertFunctionalExtension
public import NavierStokes.R3.LocalizedLaplacian
public import NavierStokes.R3.LocalizedTensorBounds
public import NavierStokes.R3.LocalizedTransport
public import NavierStokes.R3.PairedKernelBound
public import NavierStokes.R3.PressureFlux
public import NavierStokes.R3.RieszL2Bounds
public import NavierStokes.R3.ScalarEnergyBound
public import NavierStokes.R3.SchwartzCompactApproximation
public import NavierStokes.R3.SchwartzParseval
public import NavierStokes.R3.TemporalTestUniqueness
public import NavierStokes.R3.WeakFourierUniqueness
public import NavierStokes.R3.WeakTimeContinuity
public import NavierStokes.R3.WeightedInterpolation
public import NavierStokes.R3.WholeSpaceEnergyLimit
public import NavierStokes.ResidualRegularity
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Comparison with the compact candidate on all of R³

The whole-space uniqueness proof is ported from the verified R³ development.
The competitor retains exactly the smoothness and finite-energy conditions
of the comparator. The candidate's compact support supplies the reference
solution's bounds on each closed interval before time one.
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set MeasureTheory ProblemStatement
open scoped ContDiff

end NavierStokes.ComparatorBridge
