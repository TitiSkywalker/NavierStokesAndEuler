module

public import Euler.MeanHarmonicEnergy
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open EuclideanSpace

@[expose] public section

/-! Canonical Laplacian and the quantitative local harmonic energy bound. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanSolenoidal
open scoped ContDiff

theorem gradient_coordinate f (x : Space) i :
    gradient f x i = partialDerivative f i x := by
  simpa only [inner_single_right, one_mul, RCLike.conj_to_real, partialDerivative]
    using (inner_gradient_left (f := f) (x := x) (y := single i 1))

theorem laplacian_eq_coordinate_sum (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) x :
    Δ f x = ∑ i, partialDerivative (partialDerivative f i) i x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp [basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change _ = (fderiv ℝ (fderiv ℝ f · (EuclideanSpace.single i 1)) x)
    (single i 1)
  rw [fderiv_clm_apply (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt : DifferentiableAt ℝ (fderiv ℝ f) x) (differentiableAt_const _)]
  simp

/-- The Laplacian used in the harmonic argument is the canonical one. -/
theorem divergence_gradient_eq_laplacian (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) x :
    divergence (gradient f) x = Δ f x := by
  rw [divergence_eq_coordinate_sum, laplacian_eq_coordinate_sum f hf x]
  apply Finset.sum_congr rfl
  intro i _
  rw [← fderiv_coordinate (gradient f) x
    (((contDiff_gradient hf).differentiable (by simp)).differentiableAt) i]
  rw [(funext fun y => gradient_coordinate f y i : (gradient f · i) = partialDerivative f i)]
  rfl

theorem norm_sub_sq_le_twice (a b : Space) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hab := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- The usual Caccioppoli inequality, with an explicit universal constant. -/
theorem caccioppoli_bound (η h : Space → ℝ)
    (hcη : HasCompactSupport η) (hη : ContDiff ℝ ∞ η) (hh : ContDiff ℝ ∞ h)
    (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) :
    (∫ x, η x ^ 2 * ‖gradient h x‖ ^ 2) ≤
      4 * ∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2 := by
  have hA : Integrable (‖gradient (η * h) ·‖ ^ 2) :=
    ((contDiff_gradient (hη.mul hh)).continuous.norm.pow 2).integrable_of_hasCompactSupport ((compactSupport_gradient (hcη.mul_right (f' := h) : HasCompactSupport (η * h))).comp_left (g := fun v => ‖v‖ ^ 2) (by simp) : HasCompactSupport (‖gradient (η * h) ·‖ ^ 2))
  have hC : Integrable (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2) :=
    ((hh.continuous.pow 2).mul ((contDiff_gradient hη).continuous.norm.pow 2)).integrable_of_hasCompactSupport (((compactSupport_gradient hcη).comp_left (g := fun v => ‖v‖ ^ 2) (by simp)).mul_left
        (f := fun x => h x ^ 2) : HasCompactSupport (fun x => h x ^ 2 * ‖gradient η x‖ ^ 2))
  have hD : Integrable (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2) :=
    ((hη.continuous.pow 2).mul ((contDiff_gradient hh).continuous.norm.pow 2)).integrable_of_hasCompactSupport ((hcη.comp_left (g := fun s => s ^ 2) (by simp)).mul_right
        (f' := fun x => ‖gradient h x‖ ^ 2) : HasCompactSupport (fun x => η x ^ 2 * ‖gradient h x‖ ^ 2))
  have hE := integral_mono hD ((hA.const_mul 2).add (hC.const_mul 2)) (fun x ↦ show η x ^ 2 * ‖gradient h x‖ ^ 2 ≤
      2 * ‖gradient (η * h) x‖ ^ 2 + 2 * (h x ^ 2 * ‖gradient η x‖ ^ 2) by
      have hB := norm_sub_sq_le_twice (gradient (η * h) x) (h x • gradient η x)
      rw [← (show η x • gradient h x = gradient (η * h) x - h x • gradient η x by
          rw [gradient_mul ((hη.differentiable (by simp)).differentiableAt)
            ((hh.differentiable (by simp)).differentiableAt)]
          abel)] at hB
      simpa [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hB)
  simp [Pi.add_apply] at hE
  simp only [integral_add (hA.const_mul 2) (hC.const_mul 2), integral_const_mul, (fun (η h : Space → ℝ) hcη hη hh (hharmonic : ∀ x ∈ tsupport η, Δ h x = 0) ↦ ((caccioppoli_identity η h hcη hη hh (fun x hx => (divergence_gradient_eq_laplacian h hh x).trans (hharmonic x hx))) : (∫ x, ‖gradient (η * h) x‖ ^ 2) = ∫ x, h x ^ 2 * ‖gradient η x‖ ^ 2)) η h hcη hη hh hharmonic] at hE
  linarith

end EulerMeanHarmonic
