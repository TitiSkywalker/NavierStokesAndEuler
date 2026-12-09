module

public import Euler.CylinderTerminalAmplitude
public import Euler.CylinderEndpointBudget
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
Actual fixed-Hq mixed-word estimates for unit terminal data. The spatial
radius is unchanged; the coordinate/velocity use two shifts and the true
time derivative uses three. Every inverse guard is source-only.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients.EndpointBudget

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerGevrey EulerParameterWordGevrey EulerFixedEvolutionSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EndpointBudget D ι q) (directions : ι → LiftTangent)
  (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a => translate P a Y))
  (d : ℕ) (hYb : ∀ n, block directions q (fun a => translate P a Y) n 0 ≤ majorant L.R d n)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
include hY hYb in
omit [CompleteSpace U] [CompleteSpace E] in
theorem constant_unit_bound n :
    block directions q (fun a => pathTranslate P a
      (ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y))) n 0 ≤ T⁻¹*majorant L.R d n := by
  have hs := block_smul_le directions q T⁻¹
    (fun a => pathTranslate P a (ContinuousMap.const (Icc (0 : ℝ) T) Y))
    (constantPath_orbit_contDiff P Y hY) n 0
  rw [abs_of_nonneg (inv_nonneg.2 D.time_pos.le)] at hs
  have he : ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y) =
      T⁻¹ • ContinuousMap.const (Icc (0 : ℝ) T) Y := rfl
  rw [he]
  simp [map_smul]
  exact hs.trans (mul_le_mul_of_nonneg_left ((constantPath_block_le (K := Icc (0 : ℝ) T) P directions q Y hY n 0).trans (hYb n)) (inv_nonneg.2 D.time_pos.le))

include hdir hY hYb

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
omit [CompleteSpace U] [CompleteSpace E] in
theorem forcing_unit_bound n :
    block directions q (fun a => pathTranslate P a (D.endpointForcing P Y)) n 0 ≤
      endpointForcingCost ι q T L.Rc L.C₁*majorant L.R d n := by
  let Z := ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)
  have hz : ContDiff ℝ ∞ (fun a => pathTranslate P a Z) :=
    endpointConstant_orbit_contDiff P Y hY
  have he : D.endpointForcing P Y = (2 : ℝ) • fullMultiplierMap P D.Q₁ Z := rfl
  rw [he]
  simp [map_smul]
  apply ((block_smul_le directions q (2 : ℝ)
      (fun a => pathTranslate P a (fullMultiplierMap P D.Q₁ Z))
      (product_orbit_contDiff P D.Q₁ L.frameDerivative_smooth Z hz) n 0).trans (mul_le_mul_of_nonneg_left (product_orbit_block_bound P D.Q₁ L.frameDerivative_smooth directions hdir q Z hz
      L.Rc L.C₁ L.R T⁻¹ L.Rc_nonneg L.C₁_nonneg (inv_nonneg.2 D.time_pos.le)
      L.radius_bounds.2 L.frameDerivative_bound d (L.constant_unit_bound P directions Y hY d hYb) n) (abs_nonneg (2 : ℝ)))).trans_eq
  unfold endpointForcingCost
  norm_num
  ring

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem coordinate_unit_bound n :
    block directions q (fun a => pathTranslate P a (D.endpointCoordinate P Y)) n 0 ≤
      L.coordinateCost*majorant L.R (d+2) n := by
  have hf := D.endpointForcing_orbit_contDiff P L.frameDerivative_smooth Y hY
  rw [D.endpointCoordinate_eq_forced P Y]
  simp [map_sub]
  exact (block_sub_le directions q _ _ (endpointConstant_orbit_contDiff P Y hY) (D.velocityPath_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth
      (D.endpointForcing P Y) hf) n 0).trans
    (by simpa [coordinateCost,add_mul] using add_le_add ((L.constant_unit_bound P directions Y hY d hYb n).trans
        (mul_le_mul_of_nonneg_left (majorant_mono_shift L.R L.radius_bounds.1 d (d+2) n (by omega))
          (inv_nonneg.2 D.time_pos.le))) (D.continuousVelocity_block_bound P directions hdir q
        L.frame_smooth L.frameDerivative_smooth L.hessian_smooth L.Rc L.C₀ L.C₁ L.CH
        (endpointForcingCost ι q T L.Rc L.C₁) L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
        L.CH_nonneg L.forcingCost_nonneg L.frame_bound L.frameDerivative_bound L.hessian_bound
        L.weak_radius L.strong_radius L.time_le_one (D.endpointForcing P Y) hf d
        (L.forcing_unit_bound P directions hdir Y hY d hYb) n 0))

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem acceleration_unit_bound n :
    block directions q (fun a => pathTranslate P a (D.endpointAcceleration P Y)) n 0 ≤
      majorant L.R (d+3) n := by
  have hf := D.endpointForcing_orbit_contDiff P L.frameDerivative_smooth Y hY
  rw [D.endpointAcceleration_eq_forced P Y]
  simp [map_neg]
  exact (show block directions q
      (fun a => -pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) n 0 ≤
      block directions q
        (fun a => pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) n 0 by simpa [neg_one_smul,abs_neg,abs_one,one_mul] using (block_smul_le directions q (-1 : ℝ)
            (fun a => pathTranslate P a (D.accelerationPath P (D.endpointForcing P Y))) (D.accelerationPath_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth
                (D.endpointForcing P Y) hf) n 0)).trans (D.accelerationPath_block_bound P directions hdir q
      L.frame_smooth L.frameDerivative_smooth L.hessian_smooth L.Rc L.C₀ L.C₁ L.CH
      (endpointForcingCost ι q T L.Rc L.C₁) L.R L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg
      L.CH_nonneg L.forcingCost_nonneg L.frame_bound L.frameDerivative_bound L.hessian_bound
      L.weak_radius L.strong_radius L.time_le_one L.uniform_radius (D.endpointForcing P Y) hf d
      (L.forcing_unit_bound P directions hdir Y hY d hYb) n 0)

theorem velocity_unit_bound n :
    block directions q (fun a => pathTranslate P a (D.endpointVelocity P Y)) n 0 ≤
      L.velocityCost*majorant L.R (d+2) n := by
  change block directions q (fun a => pathTranslate P a
    (fullMultiplierMap P D.Q (D.endpointCoordinate P Y))) n 0 ≤ _
  exact product_orbit_block_bound P D.Q L.frame_smooth directions hdir q (D.endpointCoordinate P Y)
    (D.endpointCoordinate_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY)
    L.Rc L.C₀ L.R L.coordinateCost L.Rc_nonneg L.C₀_nonneg L.coordinateCost_nonneg
    L.radius_bounds.2 L.frame_bound (d+2) (L.coordinate_unit_bound P directions hdir Y hY d hYb) n

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem derivative_unit_bound n :
    block directions q (fun a => pathTranslate P a (D.endpointDerivative P Y)) n 0 ≤
      L.derivativeCost*majorant L.R (d+3) n := by
  have hv := D.endpointCoordinate_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY
  have ha := D.endpointAcceleration_orbit_contDiff P L.frame_smooth L.frameDerivative_smooth L.hessian_smooth Y hY
  have he : D.endpointDerivative P Y = fullMultiplierMap P D.Q₁ (D.endpointCoordinate P Y)+
      fullMultiplierMap P D.Q (D.endpointAcceleration P Y) := rfl
  rw [he]
  simp [map_add]
  exact (block_add_le directions q _ _
    (product_orbit_contDiff P D.Q₁ L.frameDerivative_smooth _ hv)
    (product_orbit_contDiff P D.Q L.frame_smooth _ ha) n 0).trans
    (by simpa [derivativeCost,mul_one,add_mul] using add_le_add (product_orbit_block_bound P D.Q₁ L.frameDerivative_smooth directions hdir q
        (D.endpointCoordinate P Y) hv L.Rc L.C₁ L.R L.coordinateCost L.Rc_nonneg L.C₁_nonneg
        L.coordinateCost_nonneg L.radius_bounds.2 L.frameDerivative_bound (d+3) (fun (k) ↦ (((L.coordinate_unit_bound P directions hdir Y hY d hYb k).trans
            (mul_le_mul_of_nonneg_left (majorant_mono_shift L.R L.radius_bounds.1 (d+2) (d+3) k (by omega))
              L.coordinateCost_nonneg)) : block directions q (fun a => pathTranslate P a (D.endpointCoordinate P Y)) k 0 ≤
          L.coordinateCost*majorant L.R (d+3) k)) n) (product_orbit_block_bound P D.Q L.frame_smooth directions hdir q
              (D.endpointAcceleration P Y) ha L.Rc L.C₀ L.R 1 L.Rc_nonneg L.C₀_nonneg
              zero_le_one L.radius_bounds.2 L.frame_bound (d+3) (fun (k) ↦ show block directions q (fun a => pathTranslate P a (D.endpointAcceleration P Y)) k 0 ≤
                1*majorant L.R (d+3) k by simpa [one_mul] using L.acceleration_unit_bound P directions hdir Y hY d hYb k) n))

end EulerCylinderDirichlet.Coefficients.EndpointBudget
