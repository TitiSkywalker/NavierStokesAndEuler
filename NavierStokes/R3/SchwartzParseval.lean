module

public import NavierStokes.R3.ComparisonFourierSetup
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-!
# Fourier pairings and Parseval on Schwartz functions

These identities concern the ordinary Fourier integral on Euclidean space.
They use Fourier inversion on Schwartz functions, without introducing an
extension of the Fourier transform to all of `L²`.
-/


noncomputable section

open MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

namespace NavierStokesR3.SchwartzParseval
open scoped FourierTransform ComplexConjugate RealInnerProductSpace

open ProblemStatement Comparison

/-- Conjugation changes the sign in the Fourier kernel. -/
theorem fourier_conj_apply (f : Space → ℂ) ξ :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕⁻ f ξ) := by simp [fourier_eq, fourierInv_eq, ← integral_conj, Circle.smul_def, smul_eq_mul, map_mul, Circle.starRingEnd_addChar, integral_congr_ae]

/-- The Hermitian pairing of two Schwartz functions is preserved by Fourier transform. -/
theorem integral_fourier_mul_conj (f g : ComplexTest) :
    (∫ ξ, 𝓕 f ξ * conj (𝓕 g ξ)) =
      ∫ x, f x * conj (g x) := by
  have hg : Integrable (fun ξ => conj (𝓕 g ξ)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
      (FourierTransform.fourierCLE ℂ ComplexTest g).integrable
  simp [SchwartzMap.fourier_coe] at hg ⊢
  rw [(fun {f g : Space → ℂ}
      (hf : Integrable f) (hg : Integrable g) ↦ show (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x by
      simpa [FourierTransform.fourier, smul_eq_mul, flip_innerₗ] using
        (VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := fourierChar) (L := innerₗ Space)
          (μ := (volume : Measure Space)) (ν := (volume : Measure Space))
          continuous_fourierChar (innerSL ℝ).continuous₂ hf hg)) f.integrable hg]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [fourier_conj_apply, g.continuous.fourierInv_fourier_eq g.integrable (FourierTransform.fourierCLE ℂ ComplexTest g).integrable]

/-- A Schwartz function has a finite squared `L²` norm. -/
theorem integrable_norm_sq (f : ComplexTest) :
    Integrable (fun x => ‖f x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1 (f.memLp 2)

/-- The Fourier transform of a Schwartz function has a finite squared `L²` norm. -/
theorem integrable_norm_sq_fourier (f : ComplexTest) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by simp [integrable_norm_sq]

end NavierStokesR3.SchwartzParseval
