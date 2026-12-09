module

public import Euler.MeanBoundaryDerivative
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-! Full spatial-parameter smoothness of the actual localized Newtonian operators. -/

noncomputable section

namespace EulerMeanBoundary

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerMeanGradientTest Filter
open scoped ContDiff Topology

theorem Cutoff.translate_add (χ : Cutoff) (a b : Space) :
    (χ.translate a).translate b = χ.translate (a+b) := by
  apply Cutoff.ext
  funext x
  change χ.field ((x+b)+a) = χ.field (x+(a+b))
  congr 1
  abel

theorem Cutoff.directional_translate (χ : Cutoff) (a b : Space) :
    (χ.translate b).directional a = (χ.directional a).translate b := by
  apply Cutoff.ext
  funext x
  change (fderiv ℝ (fun y => χ.field (y+b)) x) a = (fderiv ℝ χ.field (x+b)) a
  rw [fderiv_comp_add_right]

theorem Cutoff.directional_add (χ : Cutoff) (a b : Space) :
    χ.directional (a+b) = (χ.directional a).add (χ.directional b) := by
  apply Cutoff.ext
  exact funext fun x => (fderiv ℝ χ.field x).map_add a b

theorem Cutoff.directional_smul (χ : Cutoff) (c : ℝ) (a : Space) :
    χ.directional (c • a) = (χ.directional a).scale c := by
  apply Cutoff.ext
  exact funext fun x => (fderiv ℝ χ.field x).map_smul c a

section LinearCutoffOperation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative with respect to a translation parameter of an operation linear in the cutoff. -/
def cutoffDirectionalMap (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) : Space →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => L (χ.directional a)
      map_add' := fun a b => by rw [Cutoff.directional_add, hadd]
      map_smul' := fun c a => by rw [Cutoff.directional_smul, hsmul]; rfl }

@[simp] theorem cutoffDirectionalMap_apply (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ) (χ : Cutoff) (a : Space) :
    cutoffDirectionalMap L hadd hsmul χ a = L (χ.directional a) := rfl

/-- The proved cutoff dual norm and a genuine Taylor remainder give the full Fréchet derivative. -/
theorem cutoffOperation_hasFDerivAt (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) (a : Space) :
    HasFDerivAt (fun b : Space => L (χ.translate b))
      (cutoffDirectionalMap L hadd hsmul (χ.translate a)) a := by
  obtain ⟨R, M₂, M₃, hM₂, hM₃, hs, h₂, h₃⟩ := (χ.translate a).exists_taylor_controls
  apply hasFDerivAt_iff_tendsto.2
  refine squeeze_zero' (Eventually.of_forall (fun b =>
    mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))) ?_ ?_
      (g := fun b : Space => cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖)
  · filter_upwards [(show ∀ᶠ b : Space in 𝓝 a, ‖b-a‖ ≤ 1 by
      exact ((show ContinuousAt (fun b : Space => ‖b-a‖) a by fun_prop).eventually (gt_mem_nhds (by simp : ‖a-a‖ < 1))).mono (fun _ h => h.le))] with b hb
    calc
      _ ≤ ‖b-a‖⁻¹ * (cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖^2) :=
        mul_le_mul_of_nonneg_left ((fun (b : Space) (hb : ‖b-a‖ ≤ 1) ↦ show ‖L (χ.translate b) - L (χ.translate a) -
        cutoffDirectionalMap L hadd hsmul (χ.translate a) (b-a)‖ ≤
          cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖^2 by
            rw [cutoffDirectionalMap_apply, ← (fun (L : Cutoff → E)
              (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
              (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ) (χ : Cutoff) (a b : Space) ↦ show L ((χ.translate a).differenceError (b-a) 1) =
                L (χ.translate b) - L (χ.translate a) - L ((χ.translate a).directional (b-a)) by
                rw [Cutoff.differenceError, hsub, Cutoff.differenceQuotient, hsmul, hsub]
                simp only [inv_one, one_smul, Cutoff.translate_add, add_sub_cancel]) L hsmul hsub]
            simpa only [abs_one, mul_one] using ((hbound _).trans
                (cutoffBound_differenceError (χ.translate a) R M₂ M₃ hM₂ hM₃ hs h₂ h₃
                  (b-a) 1 one_ne_zero (by simpa only [one_smul] using hb)))) b hb) (inv_nonneg.2 (norm_nonneg _))
      _ = cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖ := by
        by_cases h : ‖b-a‖ = 0
        · simp only [h, inv_zero, zero_mul, mul_zero]
        · field_simp
  · have hc : Continuous (fun b : Space => cutoffDifferenceConstant R M₂ M₃ * ‖b-a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a

/-- Induction differentiates the actual cutoff repeatedly, with no smoothness hypothesis on L. -/
theorem cutoffOperation_contDiff (L : Cutoff → E)
    (hadd : ∀ χ ψ, L (χ.add ψ) = L χ + L ψ)
    (hsmul : ∀ χ c, L (χ.scale c) = c • L χ)
    (hsub : ∀ χ ψ, L (χ.sub ψ) = L χ - L ψ)
    (hbound : ∀ χ, ‖L χ‖ ≤ cutoffBound χ) (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => L (χ.translate a)) := by
  exact contDiff_iff_forall_nat_le.2 (fun n _ => (show ∀ n : ℕ, ∀ ψ : Cutoff, ContDiff ℝ n (fun a : Space => L (ψ.translate a)) by
      intro n
      induction n with
      | zero =>
        intro ψ
        exact contDiff_zero.2 (continuous_iff_continuousAt.2
          (fun a => (cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a).continuousAt))
      | succ n ih =>
        intro ψ
        apply contDiff_succ_iff_hasFDerivAt.2
        refine ⟨fun a => cutoffDirectionalMap L hadd hsmul (ψ.translate a), ?_,
          fun a => cutoffOperation_hasFDerivAt L hadd hsmul hsub hbound ψ a⟩
        apply contDiff_clm_apply_iff.2
        intro b
        simpa only [cutoffDirectionalMap_apply, Cutoff.directional_translate] using ih (ψ.directional b)) n χ)

end LinearCutoffOperation

theorem cutoffCurl_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => cutoffCurl (χ.translate a)) :=
  cutoffOperation_contDiff cutoffCurl cutoffCurl_add cutoffCurl_scale cutoffCurl_sub
    cutoffCurl_norm_le χ

theorem weakPotential_contDiff (χ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space => weakPotential (χ.translate a)) := by simp [cutoffOperation_contDiff, weakPotential_add, weakPotential_scale, weakPotential_sub, weakPotential_operatorNorm_le]

/-- Joint translation of both cutoffs is smooth in the full three-dimensional parameter. -/
theorem mixedBoundaryOperator_contDiff (χ ψ : Cutoff) :
    ContDiff ℝ ∞ (fun a : Space =>
      mixedBoundaryOperator (χ.translate a) (ψ.translate a)) :=
  (cutoffCurl_contDiff χ).clm_comp (weakPotential_contDiff ψ)

end EulerMeanBoundary
