module

public import NavierStokes.GenericSupportLocalCoefficients
public import NavierStokes.GenericSummationRealization

@[expose] public section

/-! # Actual summation residuals with support-local coefficient regularity

Every statement retains the given cutoff schedule, literal polynomial and
coefficient functions. Smoothness and growth of a nonconstant coefficient
are only needed on its common differentiated-factor support region.
-/

noncomputable section

namespace NavierStokes.GenericTupleRealization

open Set Filter ProblemStatement GenericDifferentialPolynomial DiagonalResidual
open GenericRealizationBounds GenericRealization GenericSolenoidalRealization
open scoped Topology ContDiff BigOperators

/-! ## Residual transfer from actual field approximation -/

end NavierStokes.GenericTupleRealization
