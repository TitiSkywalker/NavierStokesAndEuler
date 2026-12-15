module
public import Euler.PacketMatrixContinuity
public import Euler.PacketWithinRay
public import Euler.PacketTangentInvariant
public import Euler.PacketCoefficientMotion
public import Euler.PacketWithinStage
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The physical ray and velocity equations, the actual parent rank-one
decomposition, and physical coefficient bounds imply relative amplification
for the scaled primary.  No scaled ODE, ray lower bound, or matrix-error
estimate is assumed.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

end EulerPacketMovingFrame
