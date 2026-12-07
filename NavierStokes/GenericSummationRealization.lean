module

public import NavierStokes.GenericAngularRecovery
public import NavierStokes.GenericTupleSupport

@[expose] public section

noncomputable section

namespace NavierStokes.GenericTupleRealization

open Set Filter ProblemStatement GenericDifferentialPolynomial DiagonalResidual
open GenericRealizationBounds GenericRealization
open scoped Topology ContDiff BigOperators

end NavierStokes.GenericTupleRealization
