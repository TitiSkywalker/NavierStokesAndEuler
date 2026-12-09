module

public import NavierStokes.R3.ComparisonFourierSetup
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Order.Star.Real
open FourierTransform

@[expose] public section

/-!
# Bounded Riesz symbols and smooth Riesz transforms of test functions

The multiplier is defined at the origin by the ordinary totalized real quotient.
Its bound by one gives integrability of every polynomial moment of a multiplied
Schwartz transform, hence smoothness and boundedness of its inverse Fourier integral.
-/


noncomputable section

open MeasureTheory
open scoped ContDiff

namespace NavierStokesR3.RieszTestOperators
open scoped ContDiff

open ProblemStatement Comparison

theorem norm_rieszSymbol_le i j ξ :
    ‖rieszSymbol i j ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ, rieszSymbol]
  rw [rieszSymbol, norm_div, norm_neg, norm_mul,
    Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
  apply (div_le_one (pow_pos (norm_pos_iff.2 hξ) _ : 0 < ‖ξ‖ ^ 2)).2
  simpa [pow_two] using
    mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
      (norm_nonneg (ξ j)) (norm_nonneg ξ)

theorem norm_rieszSymbol_complex_le i j ξ :
    ‖(rieszSymbol i j ξ : ℂ)‖ ≤ 1 := by grind [Complex.norm_real, norm_rieszSymbol_le]

@[simp] theorem rieszSymbol_neg i j ξ :
    rieszSymbol i j (-ξ) = rieszSymbol i j ξ := by
  simp [rieszSymbol]

theorem rieszSymbol_mul_norm_sq i j ξ :
    rieszSymbol i j ξ * ‖ξ‖ ^ 2 = -(ξ i * ξ j) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · exact div_mul_cancel₀ _ (ne_of_gt (pow_pos (norm_pos_iff.2 hξ) 2))

theorem measurable_rieszMultiplier i j ψ :
    Measurable (fun ξ =>
      (rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ) := (Complex.continuous_ofReal.measurable.comp ((show Measurable (rieszSymbol i j) by
      exact (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable.mul
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable).neg).div
          (continuous_norm.measurable.pow_const 2)))).mul
    (FourierTransform.fourierCLE ℂ ComplexTest ψ).continuous.measurable

theorem norm_rieszMultiplier_le i j ψ ξ :
    ‖(rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ‖ ≤
      ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ := by grind [norm_mul, mul_le_of_le_one_left, norm_nonneg, norm_rieszSymbol_complex_le]

theorem integrable_rieszMultiplier i j ψ :
    Integrable (fun ξ =>
      (rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ) := by
  refine (fourierCLE ℂ ComplexTest ψ).integrable.norm.mono'
    (measurable_rieszMultiplier i j ψ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_rieszMultiplier_le i j ψ)

theorem integrable_pow_mul_norm_rieszMultiplier i j ψ
    n :
    Integrable (fun ξ => ‖ξ‖ ^ n *
      ‖(rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ‖) := by
  refine ((fourierCLE ℂ ComplexTest ψ).integrable_pow_mul volume n).mono'
    ((continuous_norm.measurable.pow_const n).mul
      (measurable_rieszMultiplier i j ψ).norm).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ξ => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_rieszMultiplier_le i j ψ ξ)
    (pow_nonneg (norm_nonneg ξ) n)

theorem contDiff_rieszTest i j ψ :
    ContDiff ℝ ∞ (rieszTest i j ψ) := by
  rw [(show rieszTest i j ψ = fun x => FourierTransform.fourier
      (fun ξ =>
        (rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ) (-x) by
      funext x
      exact Real.fourierInv_eq_fourier_neg _ x)]
  exact (Real.contDiff_fourier fun n _ => integrable_pow_mul_norm_rieszMultiplier i j ψ n : ContDiff ℝ ∞ (FourierTransform.fourier (fun ξ =>
      (rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ))).comp contDiff_id.neg

theorem continuous_rieszTest i j ψ :
    Continuous (rieszTest i j ψ) :=
  (contDiff_rieszTest i j ψ).continuous

theorem norm_rieszTest_le_integral i j ψ x :
    ‖rieszTest i j ψ x‖ ≤ ∫ ξ, ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ := by
  apply ((fun (i j : Fin 3) ψ x ↦ show ‖rieszTest i j ψ x‖ ≤
        ∫ ξ, ‖(rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ‖ by exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) i j ψ x).trans
  exact integral_mono (integrable_rieszMultiplier i j ψ).norm
    (fourierCLE ℂ ComplexTest ψ).integrable.norm (norm_rieszMultiplier_le i j ψ)

theorem exists_bound_rieszTest i j ψ :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖rieszTest i j ψ x‖ ≤ C := ⟨∫ ξ : Space, ‖(FourierTransform.fourierCLE ℂ ComplexTest ψ) ξ‖,
    integral_nonneg fun _ => norm_nonneg _, norm_rieszTest_le_integral i j ψ⟩

end NavierStokesR3.RieszTestOperators
