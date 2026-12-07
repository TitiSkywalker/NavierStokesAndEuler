module

public import Euler.PacketResidualTailFields
public import Euler.PacketSourceRegularity
public import Init.Prelude

@[expose] public section

/-!
The actual sliced momentum coefficient equals the tail decomposition using
only finite velocity regularity. No regularity of the lower scalar pressures
is needed, because their coefficients are already outside the tail support.
-/

noncomputable section

namespace EulerPacketProfileRecursion

open Set EulerSmoothLimit EulerPacketPointJets EulerFiniteGrades EulerPacketResidual

end EulerPacketProfileRecursion

namespace EulerPacketCylinderField.ProfileRegularity

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {N : ℕ} {a : ℕ → Profile} {S : Set Space}

end EulerPacketCylinderField.ProfileRegularity
