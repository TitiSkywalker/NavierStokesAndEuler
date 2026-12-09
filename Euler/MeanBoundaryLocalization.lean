module

public import Euler.MeanWeakHarmonicScaling
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Metric

@[expose] public section

/-! The source localization estimate for the constructed nonlocal boundary operator. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanBoundary
  EulerMeanCurlTensor

def boundaryLocalizationC1 : ℝ := 36 * (2 + 4 * weakHarmonicSmallBallConstant)
def boundaryLocalizationC2 : ℝ := 4 * weakHarmonicSmallBallConstant

theorem boundaryLocalizationC1_nonneg : 0 ≤ boundaryLocalizationC1 := by
  unfold boundaryLocalizationC1
  have hc := weakHarmonicSmallBallConstant_nonneg
  positivity

theorem boundaryLocalizationC2_nonneg : 0 ≤ boundaryLocalizationC2 := by
  unfold boundaryLocalizationC2
  exact mul_nonneg (by norm_num) weakHarmonicSmallBallConstant_nonneg

/-- The same estimate directly in terms of the actual boundary quadratic form. -/
theorem boundary_localization_form χ R (hR : 0 < R) z
    (hz : z ∈ solenoidalSpace)
    (hχ : ∀ x ∈ ball (0 : Space) R, χ.field x = 1)
    r (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) :
    localL2Energy (ball (0 : Space) (R*r)) z ≤
      boundaryLocalizationC1 * ⟪boundaryOperator χ z, z⟫_ℝ +
      boundaryLocalizationC2 * r^3 * ‖z‖^2 := by
  rw [boundaryOperator_energy]
  exact (fun χ R (hR : 0 < R) z
      (hz : z ∈ solenoidalSpace)
      (hχ : ∀ x ∈ ball (0 : Space) R, χ.field x = 1)
      r (hr : 0 ≤ r) (hrquarter : r ≤ 1/4) ↦ show localL2Energy (ball (0 : Space) (R*r)) z ≤
        boundaryLocalizationC1 * ‖weakPotential χ z‖^2 +
        boundaryLocalizationC2 * r^3 * ‖z‖^2 by
      let w := harmonicPart χ z
      have hA := weakHarmonic_scaled_smallBall_energy (z-w) R hR (weakHarmonicOn_sub_harmonicPart χ _ z hz hχ : WeakHarmonicOn (ball (0 : Space) R) (z-w)) r hr hrquarter
      have hw : ‖w‖^2 ≤ 36 * ‖weakPotential χ z‖^2 := by
        simpa [mul_pow, show (6:ℝ)^2 = 36 by norm_num] using (pow_le_pow_left₀ (norm_nonneg w) (harmonicPart_norm_le χ z) 2)
      have hc := weakHarmonicSmallBallConstant_nonneg
      calc
        _ ≤ 2 * localL2Energy (ball (0 : Space) (R*r)) (z-w) + 2 * ‖w‖^2 :=
          localL2Energy_le_of_decomposition _ z w
        _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * ‖z-w‖^2) + 2 * ‖w‖^2 := by
          linarith
        _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * (2*‖z‖^2+2*‖w‖^2)) +
            2 * ‖w‖^2 := by
          linarith only [(mul_le_mul_of_nonneg_left ((fun (z w : L2) ↦ show ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 by
              have h := norm_sub_le z w
              have hz := norm_nonneg z
              have hw := norm_nonneg w
              have hzw := norm_nonneg (z-w)
              nlinarith only [sq_nonneg (‖z‖-‖w‖), hA, h, hz, hw, hzw]) z w) (mul_nonneg hc (pow_nonneg hr _ : 0 ≤ r^3)))]
        _ = 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
            (2 + 4 * weakHarmonicSmallBallConstant * r^3) * ‖w‖^2 := by ring
        _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
            (2 + 4 * weakHarmonicSmallBallConstant) * ‖w‖^2 := by
          linarith only [(mul_le_mul_of_nonneg_right (show 2 + 4 * weakHarmonicSmallBallConstant * r^3 ≤
              2 + 4 * weakHarmonicSmallBallConstant by
              linarith only [(mul_le_mul_of_nonneg_left (show r^3 ≤ 1 by
                    simpa [one_pow] using (pow_le_pow_left₀ hr (show r ≤ (1:ℝ) by linarith) 3))
                  (show 0 ≤ 4 * weakHarmonicSmallBallConstant by positivity))]) (sq_nonneg ‖w‖))]
        _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
            (2 + 4 * weakHarmonicSmallBallConstant) * (36 * ‖weakPotential χ z‖^2) := by
          have H := mul_le_mul_of_nonneg_left hw
            (show 0 ≤ 2 + 4 * weakHarmonicSmallBallConstant by positivity)
          linarith only [H]
        _ = _ := by unfold boundaryLocalizationC1 boundaryLocalizationC2; ring) χ R hR z hz hχ r hr hrquarter

end EulerMeanHarmonic
