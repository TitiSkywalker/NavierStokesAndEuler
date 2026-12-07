module

public import NavierStokes.R3.WeakFourierUniqueness
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! # Orthogonality of square integrable divergence-free and curl-free fields -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators FourierTransform

namespace NavierStokesR3.H3DivCurlFourier
open scoped BigOperators FourierTransform

open ProblemStatement
open NavierStokes.ProblemStatement (coordinateVector)

end NavierStokesR3.H3DivCurlFourier
