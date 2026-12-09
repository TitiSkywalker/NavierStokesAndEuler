module

public import Euler.SmoothFlowTimeGevrey
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Frequency arithmetic for the genuine graph-flow estimates. Fixed
source constants affect only the frequency threshold. The power losses
can be made arbitrarily small, independently of any truncation order. -/

noncomputable section


namespace EulerPacketGraphFlowFrequency

open Filter Real EulerSmoothFlowGevrey

theorem physical_polynomial_bounds K B R T C1 k ell w
    (_hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hC1 : 0 ≤ C1)
    (hk : 1 ≤ k) (hell : 0 < ell) (hw : 71 ≤ w)
    (hKw : K ≤ w) (hRw : R ≤ w) (hTw : T ≤ w) (hCw : C1 ≤ w)
    (hsmall : B*w ≤ 1) :
    K*(T*B)*(1+flowRadius B R T R) ≤ B*w^5 ∧
    K*B*(1+flowRadius B R T R) ≤ B*w^5 ∧
    K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ w^6 ∧
    ell⁻¹*(4*flowRadius B R T R*(1+k)) ≤ ell⁻¹*k*w^4 ∧
    ell⁻¹*(4*flowRadius B R T (6*R)*(1+k)) ≤ ell⁻¹*k*w^4 := by
  have hw0 : 0 ≤ w := by linarith
  have hB1 : B ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ w by linarith) hB
    linarith
  have hBT : 0 ≤ T*B := mul_nonneg hT hB
  obtain ⟨hv,ha⟩ := (show 1+flowRadius B R T R ≤ w^3 ∧ 1+flowRadius B R T (6*R) ≤ w^3 by
      have hw0 : 0 ≤ w := by linarith
      have hBT : B*T ≤ 1 := (mul_le_mul_of_nonneg_left hTw hB).trans hsmall
      have hC : flowRadius B R T (6*R) ≤ 70*w^2 := by
        simpa [flowRadius] using (mul_le_mul (show 4*R+1 ≤ 5*w by linarith) (show (1+B*T)*(6*R)+2 ≤ 14*w by
            have h := mul_le_mul_of_nonneg_right (show 1+B*T ≤ 2 by linarith) (by positivity : 0 ≤ 6*R)
            linarith) (by positivity : 0 ≤ (1+B*T)*(6*R)+2) (by positivity : 0 ≤ 5*w)).trans_eq (by ring)
      have hsq : 1 ≤ w^2 := by
        nlinarith only [hw, hKw, hRw, hTw, hCw, hsmall, hw0, hC]
      have h71 : 71*w^2 ≤ w^3 := by
        have h := mul_le_mul_of_nonneg_right hw (sq_nonneg w)
        linarith
      have hb : 1+flowRadius B R T (6*R) ≤ w^3 := by linarith
      exact ⟨(add_le_add le_rfl (show flowRadius B R T R ≤ flowRadius B R T (6*R) by
          unfold flowRadius
          gcongr
          linarith)).trans hb,hb⟩)
  have hVr : 0 ≤ flowRadius B R T R := by unfold flowRadius; positivity
  have hAr : 0 ≤ flowRadius B R T (6*R) := by unfold flowRadius; positivity
  have hd : K*(T*B)*(1+flowRadius B R T R) ≤ B*w^5 := by
    calc
      _ ≤ w*(w*B)*w^3 := by gcongr
      _ = _ := by ring
  have hvb : K*B*(1+flowRadius B R T R) ≤ B*w^5 := by
    calc
      _ ≤ w*B*w^3 := by gcongr
      _ ≤ (w*B*w^3)*w := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by ring
  have hac : C1+3*B^2*R ≤ 4*w := by
    have h := mul_le_mul_of_nonneg_right (show B^2 ≤ 1 by nlinarith) hR
    linarith
  have hab : K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ w^6 := by
    calc
      _ ≤ w*(4*w)*w^3 := by gcongr
      _ = 4*w^5 := by ring
      _ ≤ w*w^5 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 5)
      _ = _ := by ring
  have hA (r : ℝ) (hr : 0 ≤ r) (hrw : 1+r ≤ w^3) :
      ell⁻¹*(4*r*(1+k)) ≤ ell⁻¹*k*w^4 := by
    have hk0 : 0 ≤ k := by linarith
    have hi : 0 ≤ ell⁻¹ := inv_nonneg.2 hell.le
    have hD : r ≤ w^3 := by linarith
    calc
      _ ≤ ell⁻¹*(4*w^3*(2*k)) := by gcongr; linarith
      _ = ell⁻¹*k*(8*w^3) := by ring
      _ ≤ ell⁻¹*k*(w*w^3) := by gcongr; linarith
      _ = _ := by ring
  exact ⟨hd,hvb,hab,hA _ hVr hv,hA _ hAr ha⟩

theorem physical_bounds_of_power ε η K k B R T C1 ell
    (hη : 0 < η) (_hηq : η ≤ 1/4) (hηε : 6*η ≤ ε)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hR : 0 ≤ R) (hT : 0 ≤ T) (hC1 : 0 ≤ C1)
    (hk : 1 ≤ k) (hell : 0 < ell)
    (hw : 71 ≤ k^η) (hKw : K ≤ k^η) (hRw : R ≤ k^η)
    (hTw : T ≤ k^η) (hCw : C1 ≤ k^η)
    (hroot : 2 ≤ k^(1/2-η)) (hsmall : B ≤ 2*k^(-(1/2 : ℝ))) :
    K*(T*B)*(1+flowRadius B R T R) ≤ k^(-(1/2 : ℝ)+ε) ∧
    K*B*(1+flowRadius B R T R) ≤ k^(-(1/2 : ℝ)+ε) ∧
    K*(C1+3*B^2*R)*(1+flowRadius B R T (6*R)) ≤ k^ε ∧
    ell⁻¹*(4*flowRadius B R T R*(1+k)) ≤ ell⁻¹*k^(1+ε) ∧
    ell⁻¹*(4*flowRadius B R T (6*R)*(1+k)) ≤ ell⁻¹*k^(1+ε) := by
  have hk0 : 0 < k := by linarith
  have hw0 : 0 ≤ k^η := rpow_nonneg hk0.le _
  obtain ⟨hd,hv,ha,hr,hr1⟩ := physical_polynomial_bounds K B R T C1 k ell (k^η)
    hK hB hR hT hC1 hk hell hw hKw hRw hTw hCw (show B*k^η ≤ 1 by
        calc
          _ ≤ (2*k^(-(1/2 : ℝ)))*k^η := mul_le_mul_of_nonneg_right hsmall hw0
          _ = 2/k^(1/2-η) := by
            rw [mul_assoc, ← rpow_add hk0]
            rw [(show -(1/2 : ℝ)+η = -(1/2-η) by ring), rpow_neg hk0.le]
            ring
          _ ≤ 1 := (div_le_one (rpow_pos_of_pos hk0 _ : 0 < k^(1/2-η))).2 hroot)
  have h6 : (k^η)^6 ≤ k^ε := by
    rw [← rpow_mul_natCast hk0.le]
    exact rpow_le_rpow_of_exponent_le hk (by norm_num; linarith)
  have hA : B*(k^η)^5 ≤ k^(-(1/2 : ℝ)+ε) := by
    calc
      _ ≤ (2*k^(-(1/2 : ℝ)))*(k^η)^5 :=
        mul_le_mul_of_nonneg_right hsmall (pow_nonneg hw0 5)
      _ ≤ (k^η*k^(-(1/2 : ℝ)))*(k^η)^5 := by gcongr; linarith
      _ = k^(-(1/2 : ℝ))*(k^η)^6 := by ring
      _ ≤ k^(-(1/2 : ℝ))*k^ε := mul_le_mul_of_nonneg_left h6 (rpow_nonneg hk0.le _)
      _ = _ := (rpow_add hk0 _ _).symm
  have hC : ell⁻¹*k*(k^η)^4 ≤ ell⁻¹*k^(1+ε) := by
    calc
      _ ≤ ell⁻¹*k*k^ε := mul_le_mul_of_nonneg_left (show (k^η)^4 ≤ k^ε by
          rw [← rpow_mul_natCast hk0.le]
          exact rpow_le_rpow_of_exponent_le hk (by norm_num; linarith)) (by positivity)
      _ = ell⁻¹*(k^(1 : ℝ)*k^ε) := by rw [rpow_one]; ring
      _ = _ := by rw [← rpow_add hk0]
  exact ⟨hd.trans hA,hv.trans hA,ha.trans h6,hr.trans hC,hr1.trans hC⟩

end EulerPacketGraphFlowFrequency
