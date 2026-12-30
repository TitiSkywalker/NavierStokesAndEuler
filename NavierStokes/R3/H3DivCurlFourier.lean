module
public import NavierStokes.R3.WeakFourierUniqueness
public import Mathlib.Analysis.Fourier.LpSpace
public import NavierStokes.PeriodicUniqueness
public import NavierStokes.R3.CompactSchwartz
public import NavierStokes.R3.ComparisonSetup
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Orthogonality of square integrable divergence-free and curl-free fields -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators FourierTransform

namespace NavierStokesR3.H3DivCurlFourier

open ProblemStatement
open NavierStokes.ProblemStatement (coordinateVector)

end NavierStokesR3.H3DivCurlFourier
