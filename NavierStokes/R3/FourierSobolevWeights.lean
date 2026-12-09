module

public import NavierStokes.R3.ComparisonFourierSetup
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Algebra.Order.Star.Real
open FourierTransform

@[expose] public section

/-!
# A polynomially weighted Fourier embedding

The weight is constructed by coordinate multiplication on Schwartz space.
Consequently the resulting Fourier expressions belong to ordinary `L²`.
-/


noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace NavierStokesR3.FourierSobolevWeights
open scoped BigOperators ComplexConjugate ENNReal

open ProblemStatement Comparison

/-- Multiplication by a real coordinate, acting complex linearly on tests. -/
def coordinateMul (i : Fin 3) : ComplexTest →L[ℂ] ComplexTest :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ)
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth)

@[simp] theorem coordinateMul_apply i ψ ξ :
    coordinateMul i ψ ξ = (ξ i : ℂ) * ψ ξ := by
  change ψ ξ * (ξ i : ℂ) = (ξ i : ℂ) * ψ ξ
  exact mul_comm _ _

/-- Multiplication by `1 + ‖ξ‖²`, preserving Schwartz space. -/
def oneAddNormSqMul : ComplexTest →L[ℂ] ComplexTest :=
  ContinuousLinearMap.id ℂ ComplexTest +
    (coordinateMul 0).comp (coordinateMul 0) +
    (coordinateMul 1).comp (coordinateMul 1) +
    (coordinateMul 2).comp (coordinateMul 2)

@[simp] theorem oneAddNormSqMul_apply ψ ξ :
    oneAddNormSqMul ψ ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * ψ ξ := by
  simp only [oneAddNormSqMul, _root_.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, coordinateMul_apply]
  rw [(show ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 by simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, sq_abs, add_assoc])]
  push_cast
  ring

/-- Multiplication by the fourth-order Sobolev weight on Schwartz space. -/
def weightedSchwartz : ComplexTest →L[ℂ] ComplexTest :=
  oneAddNormSqMul.comp oneAddNormSqMul

@[simp] theorem weightedSchwartz_apply ψ ξ :
    weightedSchwartz ψ ξ = (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ψ ξ := by
  simp [weightedSchwartz, ContinuousLinearMap.comp_apply, oneAddNormSqMul_apply]
  push_cast
  ring

/-- Weighted Fourier embedding of tests into ordinary complex `L²`. -/
def BCLM : ComplexTest →L[ℂ] Lp ℂ 2 (volume : Measure Space) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp
    (weightedSchwartz.comp (fourierCLE ℂ ComplexTest).toContinuousLinearMap)

/-- The linear map underlying the continuous weighted Fourier embedding. -/
def B : ComplexTest →ₗ[ℂ] Lp ℂ 2 (volume : Measure Space) :=
  BCLM.toLinearMap

theorem continuous_B : Continuous B := BCLM.continuous

theorem B_injective : Function.Injective B := by
  intro ψ φ h
  apply (fourierCLE ℂ ComplexTest).injective
  apply (show Function.Injective weightedSchwartz by
      intro ψ φ h
      apply SchwartzMap.ext
      intro ξ
      have hξ := congrArg (fun f => f ξ) h
      simp only [weightedSchwartz_apply] at hξ
      exact mul_left_cancel₀ (by
        exact_mod_cast (sq_pos_of_pos (show (0 : ℝ) < 1 + ‖ξ‖ ^ 2 by positivity)).ne') hξ)
  apply SchwartzMap.injective_toLp 2 volume h

theorem norm_weightedSchwartz_apply_sq ψ ξ :
    ‖weightedSchwartz ψ ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ 4 * ‖ψ ξ‖ ^ 2 := by
  rw [weightedSchwartz_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  ring

theorem integrable_fourierHNormSq_four ψ :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ 4 *
      ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2) volume := by
  simpa only [norm_weightedSchwartz_apply_sq] using
    ((weightedSchwartz (fourierCLE ℂ ComplexTest ψ)).memLp 2 volume).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)

theorem fourierHNormSq_three_integrand_le_four ψ ξ :
    (1 + ‖ξ‖ ^ 2) ^ 3 * ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2 ≤
      (1 + ‖ξ‖ ^ 2) ^ 4 * ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2 := by simp [mul_le_mul_of_nonneg_right, sq_nonneg, pow_le_pow_right₀, le_add_of_nonneg_right]

theorem integrable_fourierHNormSq_three ψ :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ 3 *
      ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2) volume := by
  apply (integrable_fourierHNormSq_four ψ).mono'
  · exact ((continuous_const.add (continuous_norm.pow 2)).pow 3 |>.mul
      ((fourierCLE ℂ ComplexTest ψ).continuous.norm.pow 2)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact fourierHNormSq_three_integrand_le_four ψ ξ

theorem sqrt_fourierHNormSq_three_le_norm_B ψ :
    Real.sqrt (fourierHNormSq 3 ψ) ≤ ‖B ψ‖ := by
  rw [(fun ψ ↦ show ‖B ψ‖ = Real.sqrt (fourierHNormSq 4 ψ) by
      change ‖(weightedSchwartz (fourierCLE ℂ ComplexTest ψ)).toLp 2 volume‖ = _
      rw [SchwartzMap.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((weightedSchwartz (fourierCLE ℂ ComplexTest ψ)).memLp 2 volume)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_weightedSchwartz_apply_sq]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun ξ => by positivity : 0 ≤ ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ 4 *
          ‖(fourierCLE ℂ ComplexTest ψ) ξ‖ ^ 2) _), Real.sqrt_eq_rpow]
      simp only [fourierHNormSq, one_div])]
  apply Real.sqrt_le_sqrt
  exact integral_mono (integrable_fourierHNormSq_three ψ)
    (integrable_fourierHNormSq_four ψ) (fourierHNormSq_three_integrand_le_four ψ)

theorem inner_B_eq_integral q ψ :
    @inner ℂ _ _ q (B ψ) = ∫ ξ, star (q ξ) *
      (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(fun ψ ↦ show B ψ =ᵐ[volume] fun ξ =>
        (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ by
      exact (SchwartzMap.coeFn_toLp (weightedSchwartz
        (fourierCLE ℂ ComplexTest ψ)) 2 volume).trans
          (Filter.Eventually.of_forall (weightedSchwartz_apply _))) ψ] with ξ hξ
  rw [hξ]
  simp only [RCLike.inner_apply', mul_assoc]
  rfl

end NavierStokesR3.FourierSobolevWeights
