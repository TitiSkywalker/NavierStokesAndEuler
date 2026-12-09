module

public import Euler.PacketFieldJetLp
public import Euler.LiftedSmoothTimeFieldBounds
public import Euler.CylinderJetLpAlgebra
public import Euler.PacketLiftedCoefficient
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! One fixed coefficient radius controls both the true cover sup norms
and the actual cylinder L² norms of the corrected lifted velocity. -/

noncomputable section


namespace EulerAllOrderDriftCorrection

open Set MeasureTheory EulerAllOrderCorrectionData EulerLiftedGradientSpace EulerSmoothLimit
  EulerPacketCylinderField EulerPacketProfileRecursion EulerCylinderSmoothOrbit
  EulerLiftedSmoothTimeField EulerLiftedTransportTrace EulerMetricTransport
  EulerCylinderCoordinates EulerCylinderSobolevSpace EulerSobolevGevreyOperators
  EulerCylinderJetLp EulerCylinderCoverDescent
open scoped ContDiff BoundedContinuousFunction

def liftedInputConstant (P : ℝ) [Fact (0 < P)] : ℝ := 1 + sobolevEmbeddingConstant P 3

def liftedInputRadius (R ρ : ℝ) : ℝ :=
  1 + ‖coordinateEquiv.symm.toContinuousLinearMap‖ * (R + ρ⁻¹)

theorem liftedInputConstant_one_le P [Fact (0 < P)] : 1 ≤ liftedInputConstant P := by simp [liftedInputConstant, sobolevEmbeddingConstant_nonneg]

theorem liftedInputConstant_embedding_le P [Fact (0 < P)] :
    sobolevEmbeddingConstant P 3 ≤ liftedInputConstant P := by
  dsimp [liftedInputConstant]
  linarith

theorem liftedInputRadius_pos R ρ (hR : 0 ≤ R) (hρ : 0 < ρ) :
    0 < liftedInputRadius R ρ := by
  dsimp [liftedInputRadius]
  positivity

theorem liftedInputRadius_packet R ρ (_hR : 0 ≤ R) (hρ : 0 < ρ) :
    ‖coordinateEquiv.symm.toContinuousLinearMap‖ * R ≤ liftedInputRadius R ρ := by
  have h := mul_nonneg (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap) (inv_nonneg.2 hρ.le)
  dsimp [liftedInputRadius]
  linarith

theorem liftedInputRadius_error R ρ (hR : 0 ≤ R) :
    ‖coordinateEquiv.symm.toContinuousLinearMap‖ * ρ⁻¹ ≤ liftedInputRadius R ρ := by
  have h := mul_nonneg (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap) hR
  dsimp [liftedInputRadius]
  linarith

theorem jet_envelope_mono {C D R S} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) n :
    C*R^n*(n.factorial : ℝ)^2 ≤ D*S^n*(n.factorial : ℝ)^2 := by grind [mul_le_mul_of_nonneg_right, mul_le_mul, pow_le_pow_left₀, pow_nonneg, sq_nonneg]

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {hT : 0 < T} {A : Data P T}
  (B : Budget P hT A) {raw : VectorField}

local instance instNormedAddCommGroupContinuousMultilinearMapRealFinLiftTangentSpace_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFinLiftTangentSpace_PacketLiftedCoefficientBounds (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] Space) := inferInstance
local instance instNormedAddCommGroupContinuousMultilinearMapRealFinLiftTangent_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFinLiftTangent_PacketLiftedCoefficientBounds (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionLiftTangentContinuousMultilinearMapRealFinSpace_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFinSpace_PacketLiftedCoefficientBounds (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionLiftTangentContinuousMultilinearMapRealFin_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFin_PacketLiftedCoefficientBounds (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFinSpace_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] Space)) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatBoundedContinuousFunctionLiftTangentContinuousMultilinearMapFin_PacketLiftedCoefficientBounds (n : ℕ) : NormedAddCommGroup C(Icc (0 : ℝ) T,
    LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

theorem Budget.liftedPacketCoefficient_jetSeries (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) n t :
    (jetSeries P ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) · n) =
      tensor P (fun q => transportDirection A.κ A.direction
        ((B.correctedFieldTower P).pointField t q)) n := by
  rw [(funext (B.liftedPacketCoefficient_eq_corrected P G hG t) : ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) =
      fun x => transportDirection A.κ A.direction ((B.correctedFieldTower P).pointField t (coveringMap P x)))]
  rfl

theorem Budget.liftedPacketCoefficient_memLp (G : Field P T raw)
    (hG : A.approximation = G.toFieldTower) n t :
    MemLp (jetSeries P ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) · n)
      2 (liftMeasure P) := by
  rw [B.liftedPacketCoefficient_jetSeries P G hG]
  exact tensor_map_memLp P (transportLinear A.κ A.direction) _
    ((B.correctedFieldTower P).pointField_smooth t) n ((B.correctedFieldTower P).coverTensor_memLp n t)

theorem Budget.liftedPacketCoefficient_jet_bound (G : Field P T raw)
    k R ρ C0 Cn Ce (hk : 1 ≤ k) (hκ : A.κ = k⁻¹) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hC0 : 0 ≤ C0) (hCn : 0 ≤ Cn) (hCe : 0 ≤ Ce)
    (hG : G.WordBound 6 R C0 0)
    (hN : (G.map (normalComponentMap A.direction)).WordBound 6 R (Cn/k) 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.fieldTower P).realization (n+6) t) ≤ Ce) n :
    ‖(B.liftedPacketCoefficient P G).jet n‖ ≤
      (liftedInputConstant P*((C0+Cn)/k+2*Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 := by
  have hK : 0 ≤ liftedInputConstant P := (zero_le_one.trans (liftedInputConstant_one_le P))
  have hk0 : 0 < k := by linarith
  change ‖(lift (G.toSmoothTimeField.add (B.correctionCoefficient P)) A.κ A.direction).jet n‖ ≤ _
  rw [hκ]
  apply (lift_add_inverse_scale_bound G.toSmoothTimeField (B.correctionCoefficient P)
      k hk A.direction hm (liftedInputRadius R ρ) (liftedInputConstant P*C0)
      (liftedInputConstant P*Cn) (liftedInputConstant P*Ce)
      (liftedInputRadius_pos R ρ hR hρ).le (mul_nonneg hK hCe) (fun j ↦ (((hG.toSmoothTimeField_jet_bound (by norm_num) hR hC0 j).trans
          (jet_envelope_mono (mul_nonneg hK hC0)
            (mul_nonneg (norm_nonneg _) hR)
            (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) hC0)
            (liftedInputRadius_packet R ρ hR hρ) j)) : ‖G.toSmoothTimeField.jet j‖ ≤
        (liftedInputConstant P*C0)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2)) (fun j ↦ show ‖(G.toSmoothTimeField.map (normalComponentMap A.direction)).jet j‖ ≤
        ((liftedInputConstant P*Cn)/k)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2 by
          rw [← G.toSmoothTimeField_map_jet]
          simpa [mul_div_assoc] using ((hN.toSmoothTimeField_jet_bound (by norm_num) hR (div_nonneg hCn hk0.le) j).trans
              (jet_envelope_mono (mul_nonneg hK (div_nonneg hCn hk0.le))
                (mul_nonneg (norm_nonneg _) hR)
                (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) (div_nonneg hCn hk0.le))
                (liftedInputRadius_packet R ρ hR hρ) j))) (fun j ↦ (((B.fieldTower P).toSmoothTimeField_jet_weighted j ρ Ce hρ hCe (hE j)).trans
          (jet_envelope_mono (mul_nonneg hK hCe)
            (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hρ.le))
            (mul_le_mul_of_nonneg_right (liftedInputConstant_embedding_le P) hCe)
            (liftedInputRadius_error R ρ hR) j) : ‖(B.correctionCoefficient P).jet j‖ ≤
        (liftedInputConstant P*Ce)*(liftedInputRadius R ρ)^j*(j.factorial : ℝ)^2)) n).trans_eq
  ring

theorem Budget.liftedPacketCoefficient_L2_bound (G : Field P T raw)
    (hGfield : A.approximation = G.toFieldTower)
    k R ρ C0 Cn Ce (hk : 1 ≤ k) (hκ : A.κ = k⁻¹) (hm : ‖A.direction‖ ≤ 1)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hC0 : 0 ≤ C0) (hCn : 0 ≤ Cn) (hCe : 0 ≤ Ce)
    (hG : G.WordBound 6 R C0 0)
    (hN : (G.map (normalComponentMap A.direction)).WordBound 6 R (Cn/k) 0)
    (hE : ∀ n (t : Icc (0 : ℝ) T),
      weightedNorm P 6 n ρ ((B.fieldTower P).realization (n+6) t) ≤ Ce)
    n t :
    (eLpNorm (fun q => jetSeries P
      ((B.liftedPacketCoefficient P G).field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)).toReal ≤
      (liftedInputConstant P*((C0+Cn)/k+2*Ce)) * (liftedInputRadius R ρ)^n * (n.factorial : ℝ)^2 := by
  have hk0 : 0 < k := by linarith
  have hN' := (hN.coverTensor_bound n t).trans
    (jet_envelope_mono (div_nonneg hCn hk0.le) (mul_nonneg (norm_nonneg _) hR) le_rfl
      (liftedInputRadius_packet R ρ hR hρ) n)
  rw [(fun L ↦ show (G.map L).toFieldTower.pointField t = fun q => L (G.toFieldTower.pointField t q) by
      funext q
      simpa [coveringMap_sectionPoint] using (show (G.map L).toFieldTower.pointField t (coveringMap P (sectionPoint P q)) =
          L (G.toFieldTower.pointField t (coveringMap P (sectionPoint P q))) by
          change (G.map L).toFieldTower.pointField t
              ((sectionPoint P q).1,((sectionPoint P q).2 : AddCircle P)) =
            L (G.toFieldTower.pointField t ((sectionPoint P q).1,((sectionPoint P q).2 : AddCircle P)))
          rw [(G.map L).toFieldTower_pointField_raw, G.toFieldTower_pointField_raw])) (normalComponentMap A.direction)] at hN'
  rw [B.liftedPacketCoefficient_jetSeries P G hGfield,
    B.correctedFieldTower_eq P, FieldTower.add_pointField, hGfield]
  apply ((tensor_transport_add_norm_le P A.κ A.direction
        (G.toFieldTower.pointField t) ((B.fieldTower P).pointField t)
        (G.toFieldTower.pointField_smooth t) ((B.fieldTower P).pointField_smooth t) n
        (G.toFieldTower.coverTensor_memLp n t) ((B.fieldTower P).coverTensor_memLp n t)).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ((hG.coverTensor_bound n t).trans
          (jet_envelope_mono hC0 (mul_nonneg (norm_nonneg _) hR) le_rfl
            (liftedInputRadius_packet R ρ hR hρ) n)) (abs_nonneg A.κ)) hN')
      (mul_le_mul_of_nonneg_left (((B.fieldTower P).coverTensor_weighted n ρ Ce hρ t (hE n t)).trans
          (jet_envelope_mono hCe (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hρ.le)) le_rfl
            (liftedInputRadius_error R ρ hR) n)) (add_nonneg (abs_nonneg A.κ) (norm_nonneg A.direction))))).trans
  calc
    _ = (|A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce) *
        (liftedInputRadius R ρ)^n*(n.factorial : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((show |A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce ≤ (C0+Cn)/k+2*Ce by
            calc
              _ ≤ |A.κ| * C0+Cn/k+(1+1)*Ce := add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add (show |A.κ| ≤ 1 by
                  rw [hκ, abs_of_pos (inv_pos.2 hk0)]
                  exact inv_le_one_of_one_le₀ hk) hm) hCe)
              _ = _ := by rw [hκ, abs_of_pos (inv_pos.2 hk0)]; ring).trans (by
          simpa [one_mul] using mul_le_mul_of_nonneg_right (liftedInputConstant_one_le P) (show 0 ≤ (C0+Cn)/k+2*Ce by positivity)) : |A.κ| * C0+Cn/k+(|A.κ| + ‖A.direction‖)*Ce ≤
      liftedInputConstant P*((C0+Cn)/k+2*Ce)) (pow_nonneg (liftedInputRadius_pos R ρ hR hρ).le n))
      (sq_nonneg _)

end EulerAllOrderDriftCorrection
