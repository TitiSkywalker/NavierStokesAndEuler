module

public import Euler.PacketParentForwardBudget
public import Euler.PacketForwardCommonRadius
public import Euler.PacketSourceRadiusPolynomial
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open EulerTransversePacketForward

@[expose] public section

/-! The direct-forward source radius and its literal common-radius
enlargement obey the same fixed polynomial envelope as the joined branch.
The homogeneous growth constant is arbitrary and remains an input. -/

noncomputable section

namespace EulerPacketForwardRadius

open EulerParameterWordGevrey EulerPacketRadiusPolynomial EulerPacketSourceRadius
  EulerPacketTerminalDatum EulerPacketCylinderField EulerPacketProfileRecursion
  EulerTransversePacketProvider

theorem source_radius_le T R C C1 Cp W (hW : 1 ≤ W)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR0 : 0 ≤ R) (hR : R ≤ W)
    (hC0 : 0 ≤ C) (hC : C ≤ W) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ W)
    (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ W)
    (hRi : EulerPacketParentTransverseCosts.inverseRadius R C ≤ W) :
    EulerPacketParentForwardBudget.radius 6 T R C C1 Cp ≤ sourceRadiusEnvelope W := by
  let V := primitiveLift W
  let Ri := EulerPacketParentTransverseCosts.inverseRadius R C
  have hW0 := zero_le_one.trans hW
  have hb := primitiveLift_bounds W hW0
  have hV : 1 ≤ V := hb.1
  have hV0 := zero_le_one.trans hV
  have hWV : W ≤ V := (by linarith : W ≤ W+2).trans hb.2.1
  have hCV : C ≤ V := hC.trans hWV
  have hB : C1 ≤ V := hC1.trans hWV
  have hRV : R ≤ V := hR.trans hWV
  have hi0 : 0 ≤ Ri := EulerPacketParentTransverseCosts.inverseRadius_nonneg R C hR0
  have hiv : Ri ≤ V := hRi.trans hWV
  have hA : EulerPacketParentTransverseCosts.forwardCost 6 T 0 R C C1 Cp ≤ forwardEnvelope V := by
    apply forward_scalar_le T Cp (0+2) _ (18*Ri*C*C1) (4*Ri) V
      hT0 hT1 hCp0 (by norm_num) (by
          have hc := coeff_nonneg (4*Ri) (3*Ri*C) (by positivity) (by positivity)
          unfold EulerSourceCylinderForwardSobolev.forcingCost
          positivity) (by positivity) (by positivity) hV0
      (hCp.trans hWV) ((by linarith : 0+2 ≤ W+2).trans hb.2.1) ((projected_scalar_le Ri C W hi0 hC0 hW0 hRi hC).trans hb.2.2.2.2.2.2.2)
    · calc
        18*Ri*C*C1 ≤ 18*V*V*V := by gcongr
        _ = _ := by ring
    · gcongr
  have hwi := weakEnvelope_lower_inputs V hV
  have hw1 : 1 ≤ weakEnvelope V := inverseBlockCost_one_le 6
    (hV0.trans hwi.1) hV0 (hV0.trans hwi.2.1) (hV0.trans hwi.2.2)
  have hfw := forwardEnvelope_nonneg V hV0
  unfold EulerPacketParentForwardBudget.radius
  simp [coefficientRadius_eq]
  calc
    _ ≤ 1+16*V+16*(4*V)+2*forwardEnvelope V*(16*(4*V)+1) := by gcongr
    _ ≤ sourceRadiusEnvelope W := by
      change _ ≤ 1+V+6*weakEnvelope V*(16*V+1)+64*V+2*forwardEnvelope V*(64*V+1)
      linarith only [hV0,mul_nonneg (sub_nonneg.2 hw1) (by positivity : 0 ≤ 16*V+1)]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (L : Budget D (Fin 4) 6)

theorem inverse_nonneg : 0 ≤ L.Ri :=
  (EulerTransverseForwardCoefficientGevrey.inverseRadius_bounds D.frameLower L.C₀ L.Rc L.Ri
    D.frameLower_pos L.Rc_nonneg L.forward_inverse).1

theorem common_le W (hW : 0 ≤ W) (hR : L.Rc ≤ W)
    (hC : L.C₀ ≤ W) (hC1 : L.C₁ ≤ W) (hI : L.Ri ≤ W) :
    L.commonCost ≤ commonEnvelope W := by
  have ha := coeff_nonneg W W hW hW
  have hc : coeff L.Rc L.C₀ ≤ coeff W W :=
    sobolevCoefficientAmplitude_mono_all 6 L.Rc_nonneg L.C₀_nonneg hR hC
  unfold Budget.commonCost Budget.velocityCost
    Budget.derivativeCost
  calc
    _ ≤ 3*coeff W W+physicalEnvelope W := add_le_add (by gcongr) (physicalCost_le L.Ri L.C₀ L.C₁ 1 1 W (inverse_nonneg L)
        L.C₀_nonneg L.C₁_nonneg zero_le_one zero_le_one hW hI hC hC1 le_rfl le_rfl)
    _ ≤ commonEnvelope W := by
      unfold commonEnvelope
      linarith only [ha,mul_nonneg ha (by positivity : 0 ≤ 2*W+2)]

theorem grade_sum_le N
    W (hW : 0 ≤ W) (hNR : N.Rc ≤ W) (hNC : N.C ≤ W) (hNI : N.Ri ≤ W)
    (hcommon : L.commonCost ≤ commonEnvelope W) :
    L.commonCost+L.correctorAmplitude (P := period) N+L.correctorTimeAmplitude (P := period) N+
      3*L.pressureAmplitude (P := period) N ≤ gradeEnvelope W := by
  have hn := normal_block_le N W hW hNR hNC hNI
  have hp := pressureCost_le N.Ri N.C 1 L.commonCost W N.Ri_nonneg N.C_nonneg zero_le_one
    L.commonCost_nonneg hW hNI hNC le_rfl hcommon
  have hN0 := N.blockAmplitude_nonneg
  have hN := normalEnvelope_nonneg W hW
  have hC0 := L.commonCost_nonneg
  have hC := commonEnvelope_nonneg W hW
  have hP := (Fact.out : 0 < period).le
  unfold Budget.correctorAmplitude
    Budget.correctorTimeAmplitude
    Budget.pressureAmplitude
  calc
    _ ≤ commonEnvelope W+27*(normalEnvelope W)^2*(period*commonEnvelope W)+
        108*(normalEnvelope W)^2*(period*commonEnvelope W)+3*(period*pressureEnvelope W) := by gcongr
    _ = _ := by unfold gradeEnvelope; ring

variable {M : EulerMeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : EulerMeanPacketProvider.Budget M 6 Rm)
  (N : EulerTransversePacketJoin.NormalBudget D 6 L.R) (BC : CoefficientBudget C)
  (δ : ℝ) (ξ : U)

def canonicalRadius : ℝ :=
  EulerPacketForwardCommonRadius.commonRadius LM L N BC
    (wordCost (Fin 4) 6 δ*‖ξ‖) (wordRadius (Fin 4) δ)

structure RadiusPrimitives (W : ℝ) : Prop where
  one : 1 ≤ W
  total_time : D.T ≤ 1
  mean_time : M.T ≤ 1
  mean_inverse_time : M.T⁻¹ ≤ W
  original_forward : L.R ≤ W
  original_mean : Rm ≤ W
  forward_radius : L.Rc ≤ W
  forward_frame : L.C₀ ≤ W
  forward_first : L.C₁ ≤ W
  forward_inverse : L.Ri ≤ W
  normal_radius : N.Rc ≤ W
  normal_amplitude : N.C ≤ W
  normal_inverse : N.Ri ≤ W
  mean_radius : LM.Rc ≤ W
  mean_frame : LM.CF ≤ W
  mean_first : LM.CF₁ ≤ W
  mean_forcing : LM.Cf ≤ W
  coefficient_radius : BC.Rc ≤ W
  coefficient_cost : BC.termCost ≤ W
  delta_inverse : δ⁻¹ ≤ W
  terminal : ‖ξ‖ ≤ W

theorem canonicalRadius_le_envelope W (hδ : 0 < δ)
    (H : RadiusPrimitives L LM N BC δ ξ W) :
    canonicalRadius L LM N BC δ ξ ≤ radiusEnvelope W := by
  have hW0 := zero_le_one.trans H.one
  have hg := grade_sum_le L N W hW0 H.normal_radius H.normal_amplitude H.normal_inverse (common_le L W hW0 H.forward_radius H.forward_frame H.forward_first H.forward_inverse)
  have hg0 := gradeEnvelope_nonneg W hW0
  have hC := terminalEnvelope_nonneg W hW0
  have h0 := L.commonCost_nonneg
  have h1 := L.correctorAmplitude_nonneg (P := period) N
  have h2 := L.correctorTimeAmplitude_nonneg (P := period) N
  have h3 := L.pressureAmplitude_nonneg (P := period) N
  have hB (c t : ℝ) (hc0 : 0 ≤ c) (hct : c ≤ t) :
      L.gradeRadius (P := period) N c ≤ W+gradeEnvelope W*t := by
    have hA {a : ℝ} (ha : a ≤ gradeEnvelope W) : a*c ≤ W+gradeEnvelope W*t :=
      (mul_le_mul ha hct hc0 hg0).trans (le_add_of_nonneg_left hW0)
    unfold Budget.gradeRadius
    exact max_le (H.original_forward.trans (le_add_of_nonneg_right (mul_nonneg hg0 (hc0.trans hct))))
      (max_le (hA (show L.commonCost ≤ gradeEnvelope W by linarith only [hg,h1,h2,h3])) (max_le (hA (show L.correctorAmplitude (P := period) N ≤ gradeEnvelope W by linarith only [hg,h0,h2,h3])) (max_le (hA (show L.correctorTimeAmplitude (P := period) N ≤ gradeEnvelope W by linarith only [hg,h0,h1,h3])) (hA (show 3*L.pressureAmplitude (P := period) N ≤ gradeEnvelope W by linarith only [hg,h0,h1,h2])))))
  unfold canonicalRadius EulerPacketForwardCommonRadius.commonRadius
  rw [coefficientRadius_eq]
  unfold radiusEnvelope
  linarith only [H.original_mean,H.original_forward,H.coefficient_cost,(show 16*BC.Rc ≤ 16*W by gcongr; exact H.coefficient_radius),(mean_costs_le LM W hW0 H.mean_time H.mean_inverse_time H.mean_radius
      H.mean_frame H.mean_first H.mean_forcing),(hB 1 1 zero_le_one le_rfl),(hB (wordCost (Fin 4) 6 δ*‖ξ‖) (terminalEnvelope W) (mul_nonneg (wordCost_nonneg 6 δ) (norm_nonneg ξ) : 0 ≤ wordCost (Fin 4) 6 δ*‖ξ‖) (terminal_cost_le δ W ξ hδ H.delta_inverse H.terminal)),(max_le (show 0 ≤ 16*jetEnvelope W by unfold jetEnvelope; positivity) (show wordRadius (Fin 4) δ ≤ 16*jetEnvelope W by
          rw [wordRadius,coefficientRadius_eq]
          exact mul_le_mul_of_nonneg_left (jetRadius_le δ W hδ H.delta_inverse) (by norm_num))),(show W+16*jetEnvelope W ≤ requiredEnvelope W by
      unfold requiredEnvelope
      nlinarith only [mul_nonneg (add_nonneg (weakEnvelope_nonneg W hW0) (strongEnvelope_nonneg W hW0)) (by positivity : 0 ≤ 16*W+1),
        mul_nonneg (forwardEnvelope_nonneg W hW0) (by positivity : 0 ≤ 64*W+1)]),(show W ≤ 16*jetEnvelope W by
      unfold jetEnvelope
      nlinarith only [sq_nonneg (W-1)])]

end EulerPacketForwardRadius
