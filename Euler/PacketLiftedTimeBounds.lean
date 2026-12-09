module

public import Euler.PacketLiftedCoefficientBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual lifted time coefficient has simultaneous sup and cylinder
L² bounds from the genuine approximation and correction time derivatives. -/

noncomputable section


namespace EulerAllOrderDriftCorrection

open Set MeasureTheory EulerAllOrderCorrectionData EulerLiftedGradientSpace EulerSmoothLimit
  EulerPacketCylinderField EulerPacketProfileRecursion EulerCylinderSmoothOrbit
  EulerLiftedSmoothTimeField EulerLiftedTransportTrace EulerMetricTransport
  EulerCylinderCoordinates EulerCylinderSobolevSpace EulerSobolevGevreyOperators
  EulerCylinderJetLp EulerCylinderCoverDescent
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw_t : VectorField}

local instance instNormedAddCommGroupContinuousMultilinearMapRealFinLiftTangentSpace_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFinLiftTangentSpace_PacketLiftedTimeBounds (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Space) := inferInstance
local instance instNormedAddCommGroupContinuousMultilinearMapRealFinLiftTangent_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFinLiftTangent_PacketLiftedTimeBounds (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionLiftTangentContinuousMultilinearMapRealFinSpace_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFinSpace_PacketLiftedTimeBounds (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionLiftTangentContinuousMultilinearMapRealFin_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFin_PacketLiftedTimeBounds (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFinSpace_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFin_PacketLiftedTimeBounds (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

theorem time_envelope_mono {C D R S} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) n :
    C*R^n*(n.factorial : ℝ)^2 ≤ D*S^n*(n.factorial : ℝ)^2 := by grind [mul_le_mul_of_nonneg_right, mul_le_mul, pow_le_pow_left₀, pow_nonneg, sq_nonneg]

theorem Budget.liftedPacketDerivativeCoefficient_periodic (H : Field P T raw_t)
    (c : AddSubgroup.zmultiples P) t x :
    (B.liftedPacketDerivativeCoefficient P H).field t (x.1,(c : ℝ)+x.2) =
      (B.liftedPacketDerivativeCoefficient P H).field t x := by
  have hc : coveringMap P (x.1,(c : ℝ)+x.2) = coveringMap P x :=
    EulerCylinderMeasureDescent.coveringMap_deck P c x
  change transportDirection A.κ A.direction
    (EulerCylinderSmoothOrbit.pointField P H.path H.orbit t (coveringMap P (x.1,(c : ℝ)+x.2)) +
      (B.timeDerivativeTower P).pointField t (coveringMap P (x.1,(c : ℝ)+x.2))) = _
  rw [hc]
  rfl

theorem Budget.liftedPacketDerivativeCoefficient_jetSeries (H : Field P T raw_t)
    n t :
    (jetSeries P ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) · n) =
      tensor P (fun q => transportDirection A.κ A.direction
        (H.toFieldTower.pointField t q + (B.timeDerivativeTower P).pointField t q)) n := by aesop

theorem Budget.liftedPacketDerivativeCoefficient_memLp (H : Field P T raw_t)
    n t :
    MemLp (fun q => jetSeries P
      ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) q n)
      2 (liftMeasure P) := by
  rw [B.liftedPacketDerivativeCoefficient_jetSeries P H]
  exact tensor_map_memLp P (transportLinear A.κ A.direction)
    (fun q => H.toFieldTower.pointField t q + (B.timeDerivativeTower P).pointField t q)
    (fun q => (H.toFieldTower.pointField_smooth t q).add ((B.timeDerivativeTower P).pointField_smooth t q)) n
    (tensor_add_memLp P _ _ (H.toFieldTower.pointField_smooth t)
      ((B.timeDerivativeTower P).pointField_smooth t) n
      (H.toFieldTower.coverTensor_memLp n t) ((B.timeDerivativeTower P).coverTensor_memLp n t))

theorem Budget.liftedPacketDerivativeCoefficient_L2_bound (H : Field P T raw_t)
    R ρ Ch Ce (hκ : |A.κ| ≤ 1) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hCh : 0 ≤ Ch) (hCe : 0 ≤ Ce)
    (hH : H.WordBound 6 R Ch 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.timeDerivativeTower P).realization (n+6) t) ≤ Ce)
    n t :
    (eLpNorm (fun q => jetSeries P
      ((B.liftedPacketDerivativeCoefficient P H).field t : LiftTangent → LiftTangent) q n)
      2 (liftMeasure P)).toReal ≤
      (2*liftedInputConstant P*(Ch+Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 := by
  let f := H.toFieldTower.pointField t
  let g := (B.timeDerivativeTower P).pointField t
  have hf := H.toFieldTower.pointField_smooth t
  have hg := (B.timeDerivativeTower P).pointField_smooth t
  have hF := H.toFieldTower.coverTensor_memLp n t
  have hG := (B.timeDerivativeTower P).coverTensor_memLp n t
  rw [B.liftedPacketDerivativeCoefficient_jetSeries P H]
  apply (tensor_transport_norm_le_full P A.κ A.direction (fun q => f q+g q)
      (fun q => (hf q).add (hg q)) n (tensor_add_memLp P f g hf hg n hF hG)).trans
  calc
    _ ≤ 2*(eLpNorm (tensor P (fun q => f q+g q) n) 2 (liftMeasure P)).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    _ ≤ 2*(Ch*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 +
        Ce*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left ((tensor_add_norm_le P f g hf hg n hF hG).trans (add_le_add ((hH.coverTensor_bound n t).trans
          (time_envelope_mono hCh (mul_nonneg (norm_nonneg _) hR) le_rfl (liftedInputRadius_packet R ρ hR hρ) n)) (((B.timeDerivativeTower P).coverTensor_weighted n ρ Ce hρ t (hE n t)).trans
          (time_envelope_mono hCe (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hρ.le)) le_rfl
            (liftedInputRadius_error R ρ hR) n)))) (by norm_num)
    _ = (2*(Ch+Ce))*(liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (by nlinarith [liftedInputConstant_one_le P] : 2*(Ch+Ce) ≤ 2*liftedInputConstant P*(Ch+Ce))
        (pow_nonneg (liftedInputRadius_pos R ρ hR hρ).le n)) (sq_nonneg _)

end EulerAllOrderDriftCorrection
