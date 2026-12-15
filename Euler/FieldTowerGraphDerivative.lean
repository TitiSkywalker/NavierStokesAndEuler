module
public import Euler.FieldTowerGraph
public import Euler.CylinderGraphDerivative
public import Euler.GlobalInviscidGevrey
public import Euler.InviscidCorrectionCompatibility
public import Euler.InviscidDifferencePDE
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Genuine Sobolev time derivatives of coherent towers pass to actual
spatial L² derivatives after restriction to any fixed phase graph. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerMetricTransport EulerTransportDerivatives
  EulerCylinderGraphTrace EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)]
  (A B : EulerAllOrderCorrectionData.FieldTower P T)
  (f g : Icc (0 : ℝ) T → LiftDomain P → Vector3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hg : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (g t) x))
  (ha : ∀ t, (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] f t)
  (hb : ∀ t, (B.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g t)
  (θ : Vector3 → AddCircle P) (hθ : Continuous θ)

end EulerAllOrderCorrectionData.FieldTower
