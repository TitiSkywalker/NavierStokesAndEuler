module

public import NavierStokes.R3.HilbertFunctionalExtension
public import NavierStokes.R3.FourierSobolevWeights
public import NavierStokes.R3.FourierTestDerivatives
public import NavierStokes.R3.SchwartzCompactApproximation
public import NavierStokes.R3.WeakFourierUniqueness
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
open Real

@[expose] public section

/-!
# Harmonic functionals bounded in an inhomogeneous Fourier Sobolev norm

A complex-linear Schwartz functional bounded by the Fourier `H³` norm is
represented in polynomially weighted `L²`. If it annihilates Laplacians, its
representing function vanishes away from the origin. Since volume has no atom
at the origin, the whole functional vanishes.
-/


noncomputable section

open MeasureTheory

namespace NavierStokesR3.HarmonicTestFunctionals

open ProblemStatement Comparison

abbrev FrequencyL2 := Lp ℂ 2 (volume : Measure Space)

/-- The `H³` bound supplies a Hilbert-space representative after a polynomial
Fourier embedding. No Fourier transform of arbitrary `L²` functions is needed. -/
theorem exists_inner_representation_of_fourierHNormSq_bound
    (F : ComplexTest →ₗ[ℂ] ℂ) {C} (hC : 0 ≤ C)
    (hbound : ∀ ψ, ‖F ψ‖ ≤ C * sqrt (fourierHNormSq 3 ψ)) :
    ∃ q, ∀ ψ,
      F ψ = @inner ℂ FrequencyL2 _ q (FourierSobolevWeights.B ψ) := by
  apply HilbertFunctionalExtension.exists_inner_representation
    FourierSobolevWeights.B FourierSobolevWeights.B_injective F
  intro ψ
  exact (hbound ψ).trans (mul_le_mul_of_nonneg_left
    (FourierSobolevWeights.sqrt_fourierHNormSq_three_le_norm_B ψ) hC)

/-- In particular, a functional with the stated Fourier bound is continuous
for the Schwartz topology. -/
theorem continuous_of_fourierHNormSq_bound
    (F : ComplexTest →ₗ[ℂ] ℂ) {C} (hC : 0 ≤ C)
    (hbound : ∀ ψ, ‖F ψ‖ ≤ C * sqrt (fourierHNormSq 3 ψ)) :
    Continuous F := by
  obtain ⟨q, hq⟩ := exists_inner_representation_of_fourierHNormSq_bound F hC hbound
  exact (continuous_const.inner FourierSobolevWeights.continuous_B : Continuous (fun ψ =>
      @inner ℂ FrequencyL2 _ q (FourierSobolevWeights.B ψ))).congr fun ψ => (hq ψ).symm

/-- The pressure-recovery form: harmonicity need only be known against compactly
supported tests. The Fourier bound supplies the continuity needed to pass to
all Schwartz tests. No pressure pairing outside compact support is assumed. -/
theorem eq_zero_of_compact_harmonic
    (F : ComplexTest →ₗ[ℂ] ℂ) {C} (hC : 0 ≤ C)
    (hbound : ∀ ψ, ‖F ψ‖ ≤ C * sqrt (fourierHNormSq 3 ψ))
    (hharmonic : ∀ ψ : ComplexTest, HasCompactSupport (ψ : Space → ℂ) →
      F (laplacianCLM ψ) = 0) : F = 0 := by
  apply (fun (F : ComplexTest →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
      (hbound : ∀ ψ : ComplexTest, ‖F ψ‖ ≤ C * sqrt (fourierHNormSq 3 ψ))
      (hharmonic : ∀ ψ : ComplexTest, F (laplacianCLM ψ) = 0) ↦ show F = 0 by
      obtain ⟨q, hq⟩ := exists_inner_representation_of_fourierHNormSq_bound F hC hbound
      ext ψ
      change F ψ = 0
      rw [hq, ((fun q
            (hq : ∀ ψ : ComplexTest,
              @inner ℂ FrequencyL2 _ q (FourierSobolevWeights.B (laplacianCLM ψ)) = 0) ↦ show q = 0 by
            apply WeakFourierUniqueness.eq_zero_of_integral_weight_normSq_test_eq_zero q
            intro φ
            let ψ : ComplexTest := (FourierTransform.fourierCLE ℂ ComplexTest).symm φ
            have hA := hq ψ
            rw [FourierSobolevWeights.inner_B_eq_integral] at hA
            let c : ℂ := -(4 * (Real.pi : ℂ) ^ 2)
            rw [(show (fun ξ => star (q ξ) *
                (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) *
                  FourierTransform.fourierCLE ℂ ComplexTest (laplacianCLM ψ) ξ) =
                (fun ξ => c • (star (q ξ) *
                  (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φ ξ)) by
                funext ξ
                rw [fourier_laplacianCLM_apply]
                simp [ψ, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul]
                ring), integral_smul] at hA
            change c * (∫ ξ, star (q ξ) *
              (((1 + ‖ξ‖ ^ 2) ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φ ξ) = 0 at hA
            exact (mul_eq_zero.1 hA).resolve_left (show c ≠ 0 by
                dsimp
                apply neg_ne_zero.2
                apply mul_ne_zero (by norm_num)
                exact pow_ne_zero 2 (by exact_mod_cast pi_ne_zero))) q (fun ψ => by
          rw [← hq]
          exact hharmonic ψ) : q = 0)]
      simp) F hC hbound
  intro ψ
  exact SchwartzCompactApproximation.continuous_zero_of_compactSupport
    (fun φ => F (laplacianCLM φ))
    ((continuous_of_fourierHNormSq_bound F hC hbound).comp laplacianCLM.continuous)
    hharmonic ψ

end NavierStokesR3.HarmonicTestFunctionals
