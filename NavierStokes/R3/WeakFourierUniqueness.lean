module

public import NavierStokes.R3.CompactSchwartz
public import NavierStokes.R3.ComparisonFourierSetup
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Complex

@[expose] public section

/-!
# Weak uniqueness for the weighted Fourier representation

Compact smooth functions are Schwartz functions, so a locally integrable
function annihilating every Schwartz test vanishes almost everywhere. Applied
to the weighted conjugate of an `L²` function, this removes the Fourier
Laplacian multiplier away from its single zero at the origin.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace NavierStokesR3.WeakFourierUniqueness
open scoped ContDiff ENNReal

open ProblemStatement

/-- If the weighted Fourier Laplacian pairings of an `L²` function vanish,
the function is zero in `L²`. No regularity beyond membership in `L²` is used. -/
theorem eq_zero_of_integral_weight_normSq_test_eq_zero
    (q : Lp ℂ 2 (volume : Measure Space))
    (hq : ∀ ψ : Comparison.ComplexTest,
      (∫ ξ, star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
        ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ ξ) = 0) :
    q = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.2
  filter_upwards [((fun h (hh : LocallyIntegrable h (volume : Measure Space))
         (hA : ∀ ψ : Comparison.ComplexTest, (∫ x : Space, h x * ψ x) = 0) ↦ show h =ᵐ[volume] 0 by
           apply (fun h (hh : LocallyIntegrable h (volume : Measure Space))
               (hA : ∀ g : Space → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
                 (∫ x : Space, (g x : ℂ) * h x) = 0) ↦ show h =ᵐ[volume] 0 by
               apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hh
               intro g hg hs
               rw [(show (fun x => g x • h x) =
                   (fun x => (g x : ℂ) * h x) by
                   funext x
                   apply Complex.ext <;> simp)]
               exact hA g hg hs) h hh
           intro g hg hs
           have hB :=
             hA (CompactSchwartz.ofCompactSupport (fun x => (g x : ℂ)) (ofRealCLM.contDiff.comp hg : ContDiff ℝ ∞ (fun x => (g x : ℂ))) (hs.comp_left (g := ofReal) ofReal_zero : HasCompactSupport (fun x => (g x : ℂ))))
           change (∫ x, h x * (g x : ℂ)) = 0 at hB
           simpa only [mul_comm] using hB) _
         ((show LocallyIntegrable (fun ξ =>
      star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure Space) by
             exact locallyIntegrableOn_univ.1
               (((((conjCLE.toContinuousLinearMap.comp_memLp q).locallyIntegrable (by norm_num) : LocallyIntegrable (fun ξ => star (q ξ))
                 (volume : Measure Space)).locallyIntegrableOn univ).mul_continuousOn (ofRealCLM.continuous.comp
                   ((continuous_const.add (continuous_norm.pow 2)).pow 2) : Continuous (fun ξ => (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ))).continuousOn
                 isClosed_univ.isLocallyClosed).mul_continuousOn (ofRealCLM.continuous.comp (continuous_norm.pow 2) : Continuous (fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ))).continuousOn
                 isClosed_univ.isLocallyClosed))) hq : (fun ξ =>
      star (q ξ) * (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
      =ᵐ[volume] 0), (show ∀ᵐ ξ ∂volume, ξ ≠ 0 by simp [ae_iff])] with ξ hξ hξne
  simpa only [star_star, star_zero, Pi.zero_apply] using congrArg star ((mul_eq_zero.1 ((mul_eq_zero.1 hξ).resolve_right (show ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 by simpa only [ne_eq, ofReal_eq_zero] using (pow_ne_zero 2 (norm_ne_zero_iff.2 hξne) : ‖ξ‖ ^ 2 ≠ (0 : ℝ))))).resolve_right (show (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 by simpa only [ne_eq, ofReal_eq_zero] using (pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))) : (1 + ‖ξ‖ ^ 2) ^ 2 ≠ (0 : ℝ))) : star (q ξ) = 0)

end NavierStokesR3.WeakFourierUniqueness
