module

public import NavierStokes.R3.LpNormTools
public import NavierStokes.R3.FourierTestDerivatives
public import NavierStokes.R3.SmoothSobolevL6
public import NavierStokes.R3.RieszLinearityDecay
public import NavierStokes.R3.RieszL2Bounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import NavierStokes.R3.RieszSymbolRegularity
open FourierTransform

@[expose] public section

/-!
# Differential identities for the Riesz test operators

The operators here are the actual inverse Fourier integrals from
`ComparisonFourierSetup`. Differentiation uses their integrable Fourier moments.
-/


noncomputable section

open MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace BigOperators ENNReal

namespace NavierStokesR3.RieszTestOperators
open scoped ContDiff FourierTransform RealInnerProductSpace BigOperators ENNReal

open ProblemStatement Comparison
open HarmonicTestFunctionals

/-- A coordinate derivative, retained as a Schwartz function. -/
abbrev partialTest (k : Fin 3) (ψ : ComplexTest) : ComplexTest :=
  LineDeriv.lineDerivOpCLM ℂ ComplexTest (NavierStokes.ProblemStatement.coordinateVector k) ψ

@[simp] theorem partialTest_apply k ψ x :
    partialTest k ψ x = partialD k (ψ ·) x := rfl

/-- An integrable first Fourier moment permits differentiation of the inverse
Fourier integral in every direction. -/
theorem fderiv_fourierInv_apply {f} (hf : Integrable f)
    (hf1 : Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖)) (x d : Space) :
    fderiv ℝ (𝓕⁻ f) x d =
      𝓕⁻ (fun ξ =>
        (2 * Real.pi * Complex.I) * (⟪ξ, d⟫ : ℂ) * f ξ) x := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ :=
    -(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)
  have hL : L.toLinearMap₁₂ = -innerₗ Space := rfl
  rw [(show fderiv ℝ (𝓕⁻ f) x =
      𝓕⁻ (VectorFourier.fourierSMulRight L f) x by
      simpa [fourierInv, hL] using
        (VectorFourier.hasFDerivAt_fourierIntegral L hf hf1 x).fderiv)]
  rw [(show (𝓕⁻ (VectorFourier.fourierSMulRight L f) x) d =
      𝓕⁻ (VectorFourier.fourierSMulRight L f · d) x by
      simpa [fourierInv, hL] using
        (Real.fourierIntegral_continuousLinearMap_apply'
          (L := L) (a := d) (w := x) (show Integrable (VectorFourier.fourierSMulRight L f) by
              refine (hf1.const_mul (2 * Real.pi * ‖L‖)).mono'
                hf.aestronglyMeasurable.fourierSMulRight ?_
              filter_upwards with ξ
              exact (VectorFourier.norm_fourierSMulRight_le L f ξ).trans_eq (by ring))))]
  apply congrArg (fun g : Space → ℂ => 𝓕⁻ g x)
  funext ξ
  simp [L, VectorFourier.fourierSMulRight_apply, _root_.neg_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  erw [innerSL_apply_apply]
  ring

/-- Riesz transforms commute with directional derivatives on Schwartz inputs. -/
theorem pderiv_rieszTest i j ψ d x :
    fderiv ℝ (rieszTest i j ψ) x d =
      rieszTest i j (LineDeriv.lineDerivOpCLM ℂ ComplexTest d ψ) x := by
  change fderiv ℝ (𝓕⁻ (fun ξ =>
      (rieszSymbol i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ)) x d = _
  rw [fderiv_fourierInv_apply (integrable_rieszMultiplier i j ψ)
    (by simpa [pow_one] using integrable_pow_mul_norm_rieszMultiplier i j ψ 1)]
  unfold rieszTest
  apply congrArg (fun g : Space → ℂ => 𝓕⁻ g x)
  funext ξ
  rw [(fun ψ (d ξ : Space) ↦ show (fourierCLE ℂ ComplexTest (LineDeriv.lineDerivOpCLM ℂ ComplexTest d ψ)) ξ =
        (2 * Real.pi * Complex.I) * (⟪ξ, d⟫ : ℂ) *
          (fourierCLE ℂ ComplexTest ψ) ξ by
      have hD : Integrable (fderiv ℝ (ψ ·)) :=
        (SchwartzMap.fderivCLM ℂ Space ℂ ψ).integrable
      change 𝓕 (fun x => fderiv ℝ (ψ ·) x d) ξ = _
      rw [← Real.fourier_continuousLinearMap_apply hD,
        Real.fourier_fderiv ψ.integrable ψ.differentiable hD]
      simp [VectorFourier.fourierSMulRight_apply, _root_.neg_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg,
        fourierCLE_apply, SchwartzMap.fourier_coe]
      erw [innerSL_apply_apply]
      ring)]
  ring

theorem partial_rieszTest i j ψ k x :
    partialD k (rieszTest i j ψ) x = rieszTest i j (partialTest k ψ) x :=
  pderiv_rieszTest i j ψ (NavierStokes.ProblemStatement.coordinateVector k) x

theorem partial_rieszTest_eq i j ψ k :
    partialD k (rieszTest i j ψ) = rieszTest i j (partialTest k ψ) :=
  funext (partial_rieszTest i j ψ k)

theorem memLp_partial_rieszTest i j ψ k :
    MemLp (partialD k (rieszTest i j ψ)) 2 volume := by simp [partial_rieszTest_eq, memLp_rieszTest]

/-- The three coordinate columns control the operator norm of a real-linear map. -/
theorem norm_clm_le_sum_coordinate_norms {E} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Space →L[ℝ] E) :
    ‖A‖ ≤ ∑ k, ‖A (NavierStokes.ProblemStatement.coordinateVector k)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  rw [(show A v = ∑ k,
      v k • A (NavierStokes.ProblemStatement.coordinateVector k) by
      conv_lhs => rw [← NavierStokes.PeriodicUniqueness.sum_coordinates v]
      simp [map_sum, map_smul])]
  calc
    ‖∑ k, v k • A (NavierStokes.ProblemStatement.coordinateVector k)‖ ≤
        ∑ k, ‖v k • A (NavierStokes.ProblemStatement.coordinateVector k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k, ‖v‖ * ‖A (NavierStokes.ProblemStatement.coordinateVector k)‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v k) (norm_nonneg _)
    _ = (∑ k, ‖A (NavierStokes.ProblemStatement.coordinateVector k)‖) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]

theorem memLp_partial_norm_sum i j ψ :
    MemLp (fun x => ∑ k,
      ‖partialD k (rieszTest i j ψ) x‖) 2 volume := MeasureTheory.memLp_finsetSum Finset.univ
    (fun k _ => (memLp_partial_rieszTest i j ψ k).norm)

/-- The complete spatial derivative has a finite `L²` norm. -/
theorem memLp_fderiv_rieszTest i j ψ :
    MemLp (fderiv ℝ (rieszTest i j ψ)) 2 volume := by
  refine (memLp_partial_norm_sum i j ψ).mono'
    (((contDiff_rieszTest i j ψ).of_le (by simp) : ContDiff ℝ 1 (rieszTest i j ψ)).continuous_fderiv (by simp)).aestronglyMeasurable ?_
  filter_upwards with x
  exact norm_clm_le_sum_coordinate_norms (fderiv ℝ (rieszTest i j ψ) x)

theorem memLp_rieszTest_six i j ψ :
    MemLp (rieszTest i j ψ) 6 volume :=
  smooth_memLp_six ((contDiff_rieszTest i j ψ).of_le (by simp))
    (memLp_rieszTest i j ψ) (memLp_fderiv_rieszTest i j ψ)

/-- The homogeneous `L⁶` estimate needed in the pressure flux. Both the output
and its derivative have genuine finite norms by the membership theorems above. -/
theorem lpNorm_six_rieszTest_le i j ψ :
    comparisonLpNorm 6 (rieszTest i j ψ) ≤
      3 * (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2 : ℝ) *
        comparisonLpNorm 2 (fderiv ℝ (ψ ·)) := by
  have h := smooth_eLpNorm_six_toReal_le
    ((contDiff_rieszTest i j ψ).of_le (by simp))
    (memLp_rieszTest i j ψ) (memLp_fderiv_rieszTest i j ψ)
  change comparisonLpNorm 6 (rieszTest i j ψ) ≤
    (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2 : ℝ) *
      comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) at h
  calc
    _ ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2 : ℝ) *
        comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) := h
    _ ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2 : ℝ) *
        (3 * comparisonLpNorm 2 (fderiv ℝ (ψ ·))) :=
      mul_le_mul_of_nonneg_left ((fun ψ ↦ show comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) ≤
   3 * comparisonLpNorm 2 (fderiv ℝ (ψ ·)) by
          calc
            comparisonLpNorm 2 (fderiv ℝ (rieszTest i j ψ)) ≤
                comparisonLpNorm 2 (fun x => ∑ k,
                  ‖partialD k (rieszTest i j ψ) x‖) := by
              apply LpNormTools.lpNorm_mono_of_norm_le (memLp_partial_norm_sum i j ψ)
              intro x
              rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
              exact norm_clm_le_sum_coordinate_norms (fderiv ℝ (rieszTest i j ψ) x)
            _ ≤ ∑ k, comparisonLpNorm 2 (fun x =>
                ‖partialD k (rieszTest i j ψ) x‖) :=
              (fun {E : Type} [NormedAddCommGroup E]
              (f : Fin 3 → Space → E) (hf : ∀ k, MemLp (f k) 2 volume) ↦ show comparisonLpNorm 2 (∑ k : Fin 3, f k ·) ≤ ∑ k, comparisonLpNorm 2 (f k) by
                  simpa only [Fin.sum_univ_three, Pi.add_apply] using ((LpNormTools.lpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
                      ((hf 0).add (hf 1)) (hf 2)).trans
                        (add_le_add_left (LpNormTools.lpNorm_add_le
                          (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hf 0) (hf 1)) _))) _ (fun k => (memLp_partial_rieszTest i j ψ k).norm)
            _ = ∑ k, comparisonLpNorm 2 (partialD k (rieszTest i j ψ)) := by
              simp only [comparisonLpNorm, eLpNorm_norm]
            _ ≤ ∑ k, comparisonLpNorm 2 (partialD k (ψ ·)) := Finset.sum_le_sum fun k _ => (fun (i j : Fin 3) ψ
              k ↦ show comparisonLpNorm 2 (partialD k (rieszTest i j ψ)) ≤
                comparisonLpNorm 2 (partialD k (ψ ·)) by
                  have hψ : MemLp (partialD k (ψ ·)) 2 volume := by apply ((partialTest k ψ).memLp 2 volume)
                  have h := (fun (i j : Fin 3) ψ
                      k ↦ show (∫ x, ‖partialD k (rieszTest i j ψ) x‖ ^ 2) ≤
                        ∫ x, ‖partialD k (ψ ·) x‖ ^ 2 by
                      rw [partial_rieszTest_eq]
                      simpa only [partialTest_apply] using
                        integral_norm_sq_rieszTest_le i j (partialTest k ψ)) i j ψ k
                  change l2Sq (partialD k (rieszTest i j ψ)) ≤
                    l2Sq (partialD k (ψ ·)) at h
                  rw [← LpNormTools.lpNorm_two_sq_eq_l2Sq (memLp_partial_rieszTest i j ψ k),
                    ← LpNormTools.lpNorm_two_sq_eq_l2Sq hψ] at h
                  exact (sq_le_sq₀ (LpNormTools.lpNorm_nonneg _ _) (LpNormTools.lpNorm_nonneg _ _)).1 h) i j ψ k
            _ ≤ ∑ _k, comparisonLpNorm 2 (fderiv ℝ (ψ ·)) := Finset.sum_le_sum fun k _ =>
                LpNormTools.lpNorm_mono_of_norm_le ((SchwartzMap.fderivCLM ℂ Space ℂ ψ).memLp 2 volume : MemLp (fderiv ℝ (ψ ·)) 2 volume) ((fun k x ↦ show ‖partialD k (ψ ·) x‖ ≤ ‖fderiv ℝ (ψ ·) x‖ by
                    simpa only [partialD, NavierStokes.PeriodicIntegration.spatialPartial,
                      NavierStokes.ProblemStatement.coordinateVector, PiLp.norm_single,
                      norm_one, mul_one] using
                      (fderiv ℝ (ψ ·) x).le_opNorm
                        (NavierStokes.ProblemStatement.coordinateVector k)) k)
            _ = 3 * comparisonLpNorm 2 (fderiv ℝ (ψ ·)) := by simp) ψ) (by positivity)
    _ = _ := by ring

/-- The canonical pressure functional solves the test-function Poisson equation. -/
theorem pressurePair_laplacianCLM i j g ψ :
    pressurePair i j g (laplacianCLM ψ) =
      -(∫ x, (g x : ℂ) * (partialCLM i (partialCLM j ψ)) x) := by
  simp [pressurePair, (fun (i j : Fin 3) ψ x ↦ show rieszTest i j (laplacianCLM ψ) x =
        -(partialCLM i (partialCLM j ψ)) x by
      unfold rieszTest
      rw [(funext (fun ξ ↦ show (rieszSymbol i j ξ : ℂ) *
            (fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ =
          (fourierCLE ℂ ComplexTest (-(partialCLM i (partialCLM j ψ)))) ξ by
              rw [map_neg]
              change (rieszSymbol i j ξ : ℂ) *
                  (fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ =
                -((fourierCLE ℂ ComplexTest (partialCLM i (partialCLM j ψ))) ξ)
              simp only [fourier_laplacianCLM_apply, fourier_partialCLM_apply]
              calc
                _ = -(4 * (Real.pi : ℂ) ^ 2) *
                    ((rieszSymbol i j ξ : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
                      (fourierCLE ℂ ComplexTest ψ) ξ := by ring
                _ = _ := by
                  rw [(show (rieszSymbol i j ξ : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
                  -((ξ i : ℂ) * (ξ j : ℂ)) by exact_mod_cast rieszSymbol_mul_norm_sq i j ξ)]
                  ring_nf
                  simp [Complex.I_sq]) : (fun ξ => (rieszSymbol i j ξ : ℂ) *
          (fourierCLE ℂ ComplexTest (laplacianCLM ψ)) ξ) =
          (fourierCLE ℂ ComplexTest (-(partialCLM i (partialCLM j ψ))) :
            Space → ℂ))]
      simpa only [fourierCLE_symm_apply, SchwartzMap.fourierInv_coe] using! (congrArg (fun φ => φ x)
          ((fourierCLE ℂ ComplexTest).symm_apply_apply
            (-(partialCLM i (partialCLM j ψ)))))), mul_neg, integral_neg]

end NavierStokesR3.RieszTestOperators
