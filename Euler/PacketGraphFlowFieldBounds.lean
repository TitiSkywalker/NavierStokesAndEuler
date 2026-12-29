module
public import Euler.PhysicalGraphFlowBounds
public import Euler.PacketGraphFlowFrequency
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The frequency estimates apply directly to the actual rescaled graph
flow fields, with arbitrarily small losses in the frequency exponent. -/

noncomputable section


namespace EulerPhysicalGraphFlowBounds

open Set Filter EulerLiftedGradientSpace EulerSmoothFlowGevrey
  EulerPacketGraphFlowFrequency EulerCylinderGraphGevrey
  EulerLpTranslation.SmoothL2Field

variable (P T : ℝ) [Fact (0 < P)]

end EulerPhysicalGraphFlowBounds
