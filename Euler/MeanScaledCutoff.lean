module

public import Euler.MeanBoundaryOperator
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open EulerSpatialCutoffs

@[expose] public section

/-! The actual source outer cutoff in rescaled particle labels. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerGevrey
open scoped ContDiff

def scaledCutoff (ℓ : ℝ) (hℓ : 0 < ℓ) : Cutoff where
  field := fun x => outerCutoff (ℓ • x)
  smooth := outerCutoff_contDiff.comp (contDiff_id.const_smul ℓ)
  compact := outerCutoff_compactSupport.comp_smul hℓ.ne'

theorem scaledCutoff_one_on_ball ℓ hℓ :
    ∀ x ∈ Metric.ball (0 : Space) ℓ⁻¹, (scaledCutoff ℓ hℓ).field x = 1 := by
  intro x hx
  apply (fun ℓ hℓ x hx ↦ (outerCutoff_one _ hx : (scaledCutoff ℓ hℓ).field x = 1)) ℓ hℓ
  simp [Metric.mem_ball, dist_zero_right] at hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hℓ]
  have H := mul_le_mul_of_nonneg_left hx.le hℓ.le
  rwa [mul_inv_cancel₀ hℓ.ne'] at H

theorem scaledCutoff_support ℓ hℓ :
    tsupport (scaledCutoff ℓ hℓ).field ⊆ {x | ‖ℓ • x‖ ≤ 2} := by
  intro x hx
  change ‖ℓ • x‖ ≤ 2
  simpa [Metric.mem_closedBall, dist_zero_right] using
    outerCutoff_support (tsupport_comp_subset_preimage outerCutoff (continuous_const_smul ℓ) hx : ℓ • x ∈ tsupport outerCutoff)

theorem scaledCutoff_even ℓ hℓ x :
    (scaledCutoff ℓ hℓ).field (-x) = (scaledCutoff ℓ hℓ).field x := by
  change outerCutoff (ℓ • (-x)) = _
  rw [smul_neg, outerCutoff_even]
  rfl

theorem physical_ball_eq ℓ r (hℓ : 0 < ℓ) :
    {x | ‖ℓ • x‖ < r} = Metric.ball (0 : Space) (ℓ⁻¹*r) := by
  ext x
  simp [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ,
    Metric.mem_ball, dist_zero_right]
  constructor <;> intro h
  · simpa [← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul] using (mul_lt_mul_of_pos_left h (inv_pos.2 hℓ))
  · simpa [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] using (mul_lt_mul_of_pos_left h hℓ)

end EulerMeanBoundary
