module
public import NavierStokes.SharpPhysicalLoss
public import NavierStokes.SharpLogWeights
public import NavierStokes.LocalPhysicalCopyBounds
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.SharpCommonGraphJets
open Set Function Filter ProblemStatement
open PhysicalGraphBounds PhysicalWaveSum LocalPhysicalCopyBounds
open scoped ContDiff Topology

end NavierStokes.SharpCommonGraphJets
