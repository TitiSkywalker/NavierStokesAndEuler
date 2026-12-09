module

public import NavierStokes.R3.RieszSymbolRegularity
public import NavierStokes.R3.SchwartzParseval
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Real

@[expose] public section

/-!
# Pairings for the double Riesz transform on test functions

The operator in this file is the inverse Fourier integral from
`Comparison.rieszTest`. Its even, real multiplier gives both the bilinear
transpose identity and the Hermitian Fourier pairing. No extension to an
operator on all of `L²` is used.
-/


noncomputable section

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

namespace NavierStokesR3.RieszTestOperators
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

open ProblemStatement Comparison

/-- The integrable input may also be placed on the left of the pairing. -/
theorem integrable_mul_rieszTest i j ψ
    {f} (hf : Integrable f) :
    Integrable (fun x => f x * rieszTest i j ψ x) := by
  simpa [mul_comm] using (fun (i j : Fin 3) ψ
      {f : Space → ℂ} (hf : Integrable f) ↦ show Integrable (fun x => rieszTest i j ψ x * f x) by
      apply hf.bdd_mul (continuous_rieszTest i j ψ).aestronglyMeasurable
      exact Filter.Eventually.of_forall (norm_rieszTest_le_integral i j ψ)) i j ψ hf

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Hermitian Fourier pairing for the actual double Riesz transform. -/
theorem rieszTest_pairing_fourier_conj i j (ψ φ : ComplexTest) :
    (∫ x, rieszTest i j ψ x * conj (φ x)) =
      ∫ ξ, (rieszSymbol i j ξ : ℂ) * 𝓕 ψ ξ * conj (𝓕 φ ξ) := by
  rw [rieszTest, (fun {f g : Space → ℂ}
      (hf : Integrable f) (hg : Integrable g) ↦ show (∫ x, 𝓕⁻ f x * g x) =
        ∫ ξ, f ξ * 𝓕 g (-ξ) by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := fourierChar) (L := -innerₗ Space)
        (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
        continuous_fourierChar (innerSL ℝ).continuous₂.neg hf hg
      rw [(show (-innerₗ Space).flip = -innerₗ Space by
          ext x y
          exact congrArg Neg.neg (real_inner_comm y x).symm)] at h
      simp [smul_eq_mul] at h
      change (∫ x, 𝓕⁻ f x * g x) = ∫ ξ, f ξ * 𝓕⁻ g ξ at h
      simpa [fourierInv_eq_fourier_neg] using h) (integrable_rieszMultiplier i j ψ) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp φ.integrable : Integrable (fun x => conj (φ x)))]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [SchwartzParseval.fourier_conj_apply,
    fourierInv_eq_fourier_neg, neg_neg]
  simp [FourierTransform.fourierCLE_apply, SchwartzMap.fourier_coe]

end NavierStokesR3.RieszTestOperators
