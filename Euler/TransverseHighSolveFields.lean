module
public import Euler.TransversePacketCorrectorOperator
public import Euler.CylinderCoveringDerivative
public import Euler.CylinderLocalSupport
public import Euler.TransversePacketCorrectorMean
public import Euler.TransversePacketCorrectorSupport
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual cylinder witnesses for the total high-solve operator and its literal corrector. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerCylinderSmoothOrbit EulerLpCylinderPaths

variable (P : ℝ) [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (I : InitialData P D) (raw : VectorField)

variable (h : Nonempty (Forcing P D raw))

end EulerTransversePacketProvider
