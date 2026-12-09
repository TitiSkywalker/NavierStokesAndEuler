module

public import Euler.MeanCutoffDifferenceBound
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Metric

@[expose] public section

/-! Uniform Taylor remainders for the actual smooth compact cutoffs. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanCutoffCurl
open scoped ContDiff ENNReal

-- Fix the canonical structures before forming the third nested operator space.
local instance instNormedAddCommGroupContinuousLinearMapRealIdSpace_MeanCutoffTaylor : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSpace_MeanCutoffTaylor : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSpace_1_MeanCutoffTaylor : NormedAddCommGroup (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSpace_1_MeanCutoffTaylor : NormedSpace ℝ (Space →L[ℝ] Space →L[ℝ] ℝ) := inferInstance

/-- A global second derivative bound gives the quadratic Taylor remainder directly by mean value. -/
theorem norm_linearization_remainder_le {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (hf : ContDiff ℝ ∞ f) M (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) x v :
    ‖f (x+v) - f x - fderiv ℝ f x v‖ ≤ M * ‖v‖ ^ 2 := by
  simpa [add_sub_cancel_left, pow_two, mul_assoc] using (Convex.norm_image_sub_le_of_norm_fderiv_le'
      (𝕜 := ℝ) (f := f) (s := closedBall x ‖v‖) (C := M * ‖v‖)
      (φ := fderiv ℝ f x) (x := x) (y := x+v)
      (fun y _ => (hf.differentiable (by simp)) y) (fun y hy ↦ show ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖v‖ by
          exact ((fun y ↦ ((Convex.norm_image_sub_le_of_norm_fderiv_le
              (𝕜 := ℝ) (s := Set.univ) (fun z _ => ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) : Differentiable ℝ (fderiv ℝ f)) z) (fun z _ => hD₂ z)
              (convex_univ : Convex ℝ (Set.univ : Set Space)) (Set.mem_univ x) (Set.mem_univ y)) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖)) y).trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,
            dist_eq_norm] using hy) hM)) (convex_closedBall x ‖v‖)
      (by simp) (by simp))

/-- Difference quotients converge with a quantitative first-order error. -/
theorem norm_differenceQuotient_remainder_le {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (hf : ContDiff ℝ ∞ f) M (hM : 0 ≤ M)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) a h (hh : h ≠ 0) x :
    ‖h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a‖ ≤ M * |h| * ‖a‖ ^ 2 := by
  rw [(show h⁻¹ • (f (x+h•a) - f x) - fderiv ℝ f x a =
      h⁻¹ • (f (x+h•a) - f x - fderiv ℝ f x (h•a)) by simp [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]), norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    _ ≤ |h|⁻¹ * (M * ‖h•a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_linearization_remainder_le f hf M hM hD₂ x (h•a))
        (inv_nonneg.2 (abs_nonneg h))
    _ = M * |h| * ‖a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      field_simp [abs_ne_zero.2 hh]

def Cutoff.directional (χ : Cutoff) (a : Space) : Cutoff :=
  ⟨fun x => fderiv ℝ χ.field x a,
    (χ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    χ.compact.fderiv_apply ℝ a⟩

theorem Cutoff.directional_fderiv (χ : Cutoff) a x :
    fderiv ℝ (χ.directional a).field x = fderiv ℝ (fderiv ℝ χ.field) x a := by
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ (fderiv ℝ χ.field · a) x) v = _
  rw [fderiv_clm_apply (((χ.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x : DifferentiableAt ℝ (fderiv ℝ χ.field) x) (differentiableAt_const a)]
  simpa using χ.smooth.contDiffAt.isSymmSndFDerivAt (by simp) v a

theorem Cutoff.directional_support (χ : Cutoff) a :
    tsupport (χ.directional a).field ⊆ tsupport χ.field := tsupport_fderiv_apply_subset ℝ a

/-- A compactly supported cutoff is bounded in the exact duality norm by pointwise data. -/
theorem cutoffBound_le_of_support χ R M₀ M₁
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hs : tsupport χ.field ⊆ closedBall (0 : Space) R)
    (hb : ∀ x, ‖χ.field x‖ ≤ M₀) (hdb : ∀ x, ‖fderiv ℝ χ.field x‖ ≤ M₁) :
    cutoffBound χ ≤ 3 * cutoffCurlConstant *
      (M₀ + M₁ * (volume (closedBall (0 : Space) R)).toReal ^ (1/3 : ℝ)) := by
  have hK := (isCompact_closedBall (0 : Space) R).measure_ne_top (μ := (volume : Measure Space))
  have h₀ := lpNorm_le_bound_volume χ.field χ.smooth.continuous.aestronglyMeasurable _ hK
    M₀ hM₀ hb (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))) (∞ : ℝ≥0∞)
  simp [ENNReal.toReal_top, div_zero, Real.rpow_zero, mul_one] at h₀
  have h₁ := lpNorm_le_bound_volume (fderiv ℝ χ.field)
    (χ.smooth.fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable _ hK M₁ hM₁ hdb
    (fun x hx => fderiv_of_notMem_tsupport ℝ (fun ht => hx (hs ht))) 3
  norm_num only [ENNReal.toReal_ofNat] at h₁
  unfold cutoffBound
  rw [lpNorm_gradient_eq_fderiv _ χ.smooth]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ h₁)
    (mul_nonneg (by norm_num) cutoffCurlConstant_pos.le)

def Cutoff.differenceError (χ : Cutoff) (a : Space) (h : ℝ) : Cutoff :=
  (χ.differenceQuotient a h).sub (χ.directional a)

/-- The cutoff difference quotient converges in precisely the norm controlling the boundary operator. -/
theorem cutoffBound_differenceError (χ : Cutoff) R M₂ M₃
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hs : tsupport χ.field ⊆ closedBall (0 : Space) R)
    (hD₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ χ.field) x‖ ≤ M₂)
    (hD₃ : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ.field)) x‖ ≤ M₃)
    a h (hh : h ≠ 0) (hstep : ‖h • a‖ ≤ 1) :
    cutoffBound (χ.differenceError a h) ≤ cutoffDifferenceConstant R M₂ M₃ * |h| * ‖a‖ ^ 2 := by
  refine (cutoffBound_le_of_support (χ.differenceError a h) (R+1)
      (M₂ * |h| * ‖a‖ ^ 2) (M₃ * |h| * ‖a‖ ^ 2)
      (mul_nonneg (mul_nonneg hM₂ (abs_nonneg h)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hM₃ (abs_nonneg h)) (sq_nonneg _))
      ((fun χ R
        (hs : tsupport χ.field ⊆ closedBall (0 : Space) R)
        a h (hstep : ‖h • a‖ ≤ 1) ↦ show tsupport (χ.differenceError a h).field ⊆ closedBall (0 : Space) (R+1) by
          apply (fun (χ ψ : Cutoff) K (hK : IsClosed K)
              (hχ : tsupport χ.field ⊆ K) (hψ : tsupport ψ.field ⊆ K) ↦ show tsupport (χ.sub ψ).field ⊆ K by
              apply closure_minimal _ hK
              intro x hx
              by_contra hn
              apply hx
              change χ.field x - ψ.field x = 0
              rw [(image_eq_zero_of_notMem_tsupport (fun ht => hn (hχ ht)) : χ.field x = 0), (image_eq_zero_of_notMem_tsupport (fun ht => hn (hψ ht)) : ψ.field x = 0), sub_self]) _ _ _ isClosed_closedBall
          · exact differenceQuotient_support χ R hs a h hstep
          · intro x hx
            have ht := hs (Cutoff.directional_support χ a hx)
            simp [mem_closedBall] at ht ⊢
            linarith) χ R hs a h hstep) (fun x ↦ (norm_differenceQuotient_remainder_le χ.field χ.smooth M₂ hM₂ hD₂ a h hh x : ‖(χ.differenceError a h).field x‖ ≤ M₂ * |h| * ‖a‖ ^ 2)) (fun x ↦ show ‖fderiv ℝ (χ.differenceError a h).field x‖ ≤ M₃ * |h| * ‖a‖ ^ 2 by
                rw [(fun (χ : Cutoff) a h x ↦ show fderiv ℝ (χ.differenceError a h).field x =
                    h⁻¹ • (fderiv ℝ χ.field (x+h•a) - fderiv ℝ χ.field x) -
                      fderiv ℝ (fderiv ℝ χ.field) x a by
                    change fderiv ℝ ((χ.differenceQuotient a h).field - (χ.directional a).field) x = _
                    rw [fderiv_sub (f := (χ.differenceQuotient a h).field) (g := (χ.directional a).field)
                      ((χ.differenceQuotient a h).smooth.differentiable (by simp) x)
                      ((χ.directional a).smooth.differentiable (by simp) x),
                      differenceQuotient_fderiv, Cutoff.directional_fderiv])]
                exact norm_differenceQuotient_remainder_le (fderiv ℝ χ.field)
                  (χ.smooth.fderiv_right (m := ∞) (by simp)) M₃ hM₃ hD₃ a h hh x)).trans_eq ?_
  unfold cutoffDifferenceConstant
  ring

end EulerMeanBoundary
