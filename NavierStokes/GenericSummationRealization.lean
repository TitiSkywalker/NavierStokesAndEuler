module
public import NavierStokes.GenericTupleSupport
public import NavierStokes.GenericAngularRecovery
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.GenericTupleRealization

open Set Filter ProblemStatement GenericDifferentialPolynomial DiagonalResidual
open GenericRealizationBounds GenericRealization
open scoped Topology ContDiff BigOperators

end NavierStokes.GenericTupleRealization
