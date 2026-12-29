module
public import NavierStokes.WholeDomainCompactBounds
public import NavierStokes.PhysicalStageBounds
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.WholeDomainStageBounds
open Set Filter Function ProblemStatement
open scoped Topology ContDiff BigOperators
open PhysicalWaveSum

end NavierStokes.WholeDomainStageBounds
