module

public import Euler.PacketSourceCorrectionCoefficients
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Positivity and the literal inverse identity for the pressure metric.
Both follow from the prescribed deformation and its two-sided inverse. -/

noncomputable section

namespace EulerPacketCorrectionCoefficients

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace

theorem norm_sq_lower_of_inverse {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) b (hb : 0 < b)
    (hBA : ∀ v, B (A v) = v) (hB : ‖B‖ ≤ b) v :
    b⁻¹^2*‖v‖^2 ≤ ‖A v‖^2 := by
  simpa [mul_pow] using ((sq_le_sq₀ (mul_nonneg (inv_nonneg.2 hb.le) (norm_nonneg _))
      (norm_nonneg (A v))).2 (show b⁻¹*‖v‖ ≤ ‖A v‖ by
          rw [← div_eq_inv_mul]
          exact (div_le_iff₀ hb).2 (by simpa [mul_comm] using (show ‖v‖ ≤ b*‖A v‖ by
              calc
                ‖v‖ = ‖B (A v)‖ := by rw [hBA]
                _ ≤ ‖B‖*‖A v‖ := B.le_opNorm _
                _ ≤ b*‖A v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)))))

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : EulerTransversePacketProvider.Data U)

theorem frame_adjoint_inverse t x v :
    (D.F.field t x).adjoint ((D.FInv.field t x).adjoint v) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [adjoint_inner_left,adjoint_inner_left,D.inverse_left]

theorem metric_inner t x v w :
    ⟪(metricCoefficient D).path t x v,w⟫_ℝ =
      ⟪(D.FInv.field t x).adjoint v,(D.FInv.field t x).adjoint w⟫_ℝ := by simp [adjoint_inner_right]

theorem inverseMetric_inner t x v w :
    ⟪(inverseMetricCoefficient D).path t x v,w⟫_ℝ =
      ⟪D.F.field t x v,D.F.field t x w⟫_ℝ := by simp [adjoint_inner_left]

theorem metric_coercive t x v :
    D.normalLower*‖v‖^2 ≤ ⟪(metricCoefficient D).path t x v,v⟫_ℝ := by
  rw [metric_inner,real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.FInv.field t x).adjoint (D.F.field t x).adjoint
    D.frameBound D.frameBound_pos (frame_adjoint_inverse D t x)
    (by simpa [adjoint.norm_map] using D.frame_norm t x) v

theorem inverseMetric_coercive t x v :
    D.frameLower*‖v‖^2 ≤ ⟪(inverseMetricCoefficient D).path t x v,v⟫_ℝ := by
  rw [inverseMetric_inner,real_inner_self_eq_norm_sq]
  exact norm_sq_lower_of_inverse (D.F.field t x) (D.FInv.field t x)
    D.inverseBound D.inverseBound_pos (D.inverse_left t x) (D.inverse_norm t x) v

theorem inverseMetric_inverse t x v :
    (inverseMetricCoefficient D).path t x ((metricCoefficient D).path t x v) = v := by simp [D.inverse_right, frame_adjoint_inverse]

theorem inverseMetric_symmetric t x v w :
    ⟪(inverseMetricCoefficient D).path t x v,w⟫_ℝ =
      ⟪v,(inverseMetricCoefficient D).path t x w⟫_ℝ := by grind [inverseMetric_inner, real_inner_comm]

variable (P : ℝ) [Fact (0 < P)]

theorem metricTower_coercive t x (v : Space) :
    D.normalLower*‖v‖^2 ≤ ⟪((metricTower D P).coefficient t).coefficient x v,v⟫_ℝ :=
  metric_coercive D t x.1 v

theorem inverseMetricTower_inverse t
    x (v : Space) :
    ((inverseMetricTower D P).coefficient t).coefficient x
      (((metricTower D P).coefficient t).coefficient x v) = v :=
  inverseMetric_inverse D t x.1 v

end EulerPacketCorrectionCoefficients
