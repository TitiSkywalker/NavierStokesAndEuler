module
public import Euler.PacketScaledVelocitySystem
public import Euler.ClosedIntervalDerivativeExtension
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The actual closed-interval packet equations feed the checked scalar
amplification theorem.  Endpoint derivatives are extended explicitly; only
the first two physical transport rows enter the comparison.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketStage EulerPacketPerturbation
  EulerClosedIntervalDerivativeExtension

end EulerPacketMovingFrame
