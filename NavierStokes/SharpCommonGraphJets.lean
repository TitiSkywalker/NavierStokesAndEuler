module

public import NavierStokes.SharpPhysicalLoss
public import NavierStokes.LocalPhysicalCopyBounds

@[expose] public section

noncomputable section
namespace NavierStokes.SharpCommonGraphJets
open Set Function Filter ProblemStatement
open PhysicalGraphBounds PhysicalWaveSum LocalPhysicalCopyBounds
open scoped ContDiff Topology

end NavierStokes.SharpCommonGraphJets
