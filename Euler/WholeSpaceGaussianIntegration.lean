module

public import Euler.WholeSpaceGaussianKernel
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Integration by parts for the literal whole-space Gaussian average. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integrable_kernel_smul (k : Space → ℝ) (hk : Integrable k)
    (f : Space → V) (hf : Continuous f) C (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x => k x • f x) := by
  apply (hk.norm.mul_const C).mono' (hk.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  exact Eventually.of_forall (fun x => by
    change ‖k x • f x‖ ≤ ‖k x‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

theorem fderiv_translate (f : Space → V) (hf : Differentiable ℝ f) x y :
    fderiv ℝ (fun z => f (x+z)) y = fderiv ℝ f (x+y) := by
  have h := (hf (x+y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_add x)
  change HasFDerivAt (fun z => f (x+z)) _ y at h
  simpa [comp_id] using h.fderiv

/-- Integration by parts uses genuine spatial derivatives and only the
ordinary integrability of the scalar kernel and its derivative. -/
theorem integration_by_parts (k : Space → ℝ) (hk : Differentiable ℝ k)
    (hki : Integrable k) a
    (hkai : Integrable (fderiv ℝ k · a))
    (f : Space → V) (hf : ContDiff ℝ ∞ f) C₀ C₁
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) x :
    (∫ y, k y • fderiv ℝ f (x+y) a) =
      -(∫ y, fderiv ℝ k y a • f (x+y)) := by
  have hfc : Continuous (fun y => f (x+y)) := hf.continuous.comp (continuous_const.add continuous_id)
  have hfd : Continuous (fun y => fderiv ℝ f (x+y) a) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (continuous_const.add continuous_id)).clm_apply continuous_const
  simpa [fderiv_translate f (hf.differentiable (by simp))] using (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure Space)) (f := k) (g := fun y => f (x+y)) (v := a)
      (integrable_kernel_smul _ hkai _ hfc C₀ (fun y => h₀ (x+y))) (by simpa [fderiv_translate f (hf.differentiable (by simp))] using (integrable_kernel_smul k hki _ hfd (C₁*‖a‖) (fun y ↦ ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg a)) : ‖fderiv ℝ f (x+y) a‖ ≤ C₁*‖a‖))))
      (integrable_kernel_smul k hki _ hfc C₀ (fun y => h₀ (x+y))) (fun y _ => hk y)
      (fun y _ => (hf.differentiable (by simp)).differentiableAt.comp y
        ((differentiableAt_const x).add differentiableAt_id)))

theorem average_first_identity {t} (ht : 0 < t)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) C₀ C₁
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) a x :
    average t (fderiv ℝ f · a) x =
      -(∫ y, firstKernel t a y • f (x+y)) := by
  simpa [average, kernel_fderiv] using
    integration_by_parts (kernel t) ((kernel_smooth t).differentiable (by simp))
      (kernel_integrable ht) a (show Integrable (fun y => fderiv ℝ (kernel t) y a) by simpa [kernel_fderiv] using firstKernel_integrable ht a) f hf C₀ C₁ h₀ h₁ x

theorem directional_fderiv (f : Space → V) (hf : ContDiff ℝ ∞ f) a x b :
    fderiv ℝ (fderiv ℝ f · a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const _)]
  simp

/-- Both spatial derivatives are transferred to the actual Gaussian kernel. -/
theorem average_second_identity {t} (ht : 0 < t)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) C₀ C₁ C₂
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) a b x :
    average t (fun z => fderiv ℝ (fderiv ℝ f · b) z a) x =
      ∫ y, secondKernel t a b y • f (x+y) := by
  rw [average_first_identity ht _ ((fun a ↦ (((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) : ContDiff ℝ ∞ (fderiv ℝ f · a))) b) (C₁*‖b‖) (C₂*‖b‖)
    (fun y ↦ ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h₁ y) (norm_nonneg b)) : ‖fderiv ℝ f y b‖ ≤ C₁*‖b‖)) ((fun f hf
      C₂ (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) (a x : Space) ↦ show ‖fderiv ℝ (fderiv ℝ f · a) x‖ ≤ C₂*‖a‖ by
        apply opNorm_le_bound _ (mul_nonneg ((norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (h₂ x) : 0 ≤ C₂) (norm_nonneg a))
        intro b
        rw [directional_fderiv f hf a x b]
        calc
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) x b‖*‖a‖ := le_opNorm _ _
          _ ≤ (C₂*‖b‖)*‖a‖ := by
            gcongr
            apply (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h₂ x) (norm_nonneg b))
          _ = _ := by ring) f hf C₂ h₂ b) a x]
  have h := integration_by_parts (firstKernel t a) ((firstKernel_smooth t a).differentiable (by simp))
    (firstKernel_integrable ht a) b (show Integrable (fun y => fderiv ℝ (firstKernel t a) y b) by simpa [firstKernel_fderiv] using secondKernel_integrable ht a b) f hf C₀ C₁ h₀ h₁ x
  simp [firstKernel_fderiv] at h
  rw [h, neg_neg]

/-- The genuine smoothed second derivative has a 1/t bound controlled
only by the size of the original field. Bounds on its derivatives are
used to justify integration by parts and do not enter the estimate. -/
theorem average_second_bound {t} (ht : 0 < t)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) C₀ C₁ C₂
    (h₀ : ∀ x, ‖f x‖ ≤ C₀) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C₂) a b x :
    ‖average t (fun z => fderiv ℝ (fderiv ℝ f · b) z a) x‖ ≤
      (10*(2:ℝ)^((3:ℝ)/2))*t⁻¹*‖a‖*‖b‖*C₀ := by
  rw [average_second_identity ht f hf C₀ C₁ C₂ h₀ h₁ h₂ a b x]
  have hb := norm_integral_le_of_norm_le ((secondKernel_integrable ht a b).norm.mul_const C₀)
    (f := fun y => secondKernel t a b y • f (x+y))
    (Eventually.of_forall (fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h₀ (x+y)) (norm_nonneg _)))
  rw [integral_mul_const] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (secondKernel_L1_bound ht a b) ((norm_nonneg _).trans (h₀ x) : 0 ≤ C₀))

end EulerWholeSpaceGaussian
