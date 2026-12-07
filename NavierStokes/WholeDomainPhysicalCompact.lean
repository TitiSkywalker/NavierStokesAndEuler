module

public import NavierStokes.WholeDomainCompactBounds
public import NavierStokes.PhysicalStageBounds

@[expose] public section

noncomputable section
namespace NavierStokes.WholeDomainStageBounds
open Set Filter Function ProblemStatement
open scoped Topology ContDiff BigOperators
open PhysicalWaveSum

end NavierStokes.WholeDomainStageBounds
