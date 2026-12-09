module

public import Euler.MeanScaledCutoff
public import Euler.MeanLocalizedQuadraticBound
public import Euler.MeanBoundaryLocalization
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Metric

@[expose] public section

/-! The concrete boundary lower bound used in the mean time-variational solve. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanBoundary
  EulerLiftedPressure
open scoped NNReal

/-- The exact cutoff and physical-label core from source (7)–(8). -/
theorem scaled_mean_boundary_lower_bound ℓ hℓ
    (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    Be Bc L r (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
    (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    z (hz : z ∈ solenoidalSpace) :
    -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ +
        L * ⟪boundaryOperator (scaledCutoff ℓ hℓ) z, z⟫_ℝ := by
  apply (fun χ R (hR : 0 < R)
      (hχ : ∀ x ∈ ball (0 : Space) R, χ.field x = 1)
      (M : Space → Space →L[ℝ] Space) hM
      (C : ℝ≥0) hC
      (Be Bc L r : ℝ) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc)
      (hL : boundaryLocalizationC1 * Bc ≤ L) (hr : 0 ≤ r) (hrquarter : r ≤ 1/4)
      hext
      hcore
      z (hz : z ∈ solenoidalSpace) ↦ show -(Be + boundaryLocalizationC2 * Bc * r^3) * ‖z‖^2 ≤
        ⟪coefficientOperator M hM C hC z, z⟫_ℝ + L * ⟪boundaryOperator χ z, z⟫_ℝ by
      linarith only [(localized_coefficient_lower M hM C hC
          (ball (0 : Space) (R*r)) isOpen_ball.measurableSet Be Bc hBe hext hcore z), (mul_le_mul_of_nonneg_left
          (boundary_localization_form χ R hR z hz hχ r hr hrquarter) hBc), (mul_le_mul_of_nonneg_right hL (boundaryOperator_positive χ z))]) (scaledCutoff ℓ hℓ) ℓ⁻¹ (inv_pos.2 hℓ)
    (scaledCutoff_one_on_ball ℓ hℓ) M hM C hC Be Bc L r hBe hBc hL hr hrquarter
    ?_ ?_ z hz
  · intro x hx
    apply hext x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact le_of_not_gt hx
  · intro x hx
    apply hcore x
    rw [← physical_ball_eq ℓ r hℓ] at hx
    exact hx

end EulerMeanHarmonic
