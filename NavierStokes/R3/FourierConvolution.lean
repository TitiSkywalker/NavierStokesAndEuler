module

public import NavierStokes.R3.ComparisonFourierSetup
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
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
open Real

@[expose] public section

/-!
# An inverse Fourier multiplier as a convolution

For integrable `A` and `ψ`, the inverse Fourier transform of `A * Fourier ψ`
is the convolution of `inverseFourier A` with `ψ`.  Absolute product
integrability also proves that the spatial convolution exists at every point;
no global integrability of `inverseFourier A` is required.
-/


noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokesR3.Comparison
open scoped RealInnerProductSpace

open ProblemStatement

theorem integrable_inverseFourierProduct {A ψ : Space → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) x :
    Integrable (fun p =>
      fourierChar ⟪p.1, x - p.2⟫ • (A p.1 * ψ p.2))
      ((volume : Measure Space).prod (volume : Measure Space)) := by
  refine (hA.norm.mul_prod hψ.norm).mono' ?_ ?_
  · exact (continuous_fourierChar.comp
      (continuous_fst.inner (continuous_const.sub continuous_snd)) : Continuous (fun p : Space × Space => fourierChar ⟪p.1, x - p.2⟫)).aestronglyMeasurable.smul
      (hA.aestronglyMeasurable.comp_fst.mul hψ.aestronglyMeasurable.comp_snd)
  · aesop

theorem inverseFourierProduct_integral_frequency (A ψ : Space → ℂ)
    x y :
    (∫ ξ, fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
      FourierTransform.fourierInv A (x - y) * ψ y := by simp [fourierInv_eq, Circle.smul_def, smul_eq_mul, ← mul_assoc, integral_mul_const]

/-- Convolution with an inverse Fourier transform is integrable at every fixed point. -/
theorem integrable_fourierIntegralInv_convolution {A ψ : Space → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) x :
    Integrable (fun y => FourierTransform.fourierInv A (x - y) * ψ y) := by
  apply (integrable_inverseFourierProduct hA hψ x).integral_prod_right.congr
  exact Filter.Eventually.of_forall fun y =>
    inverseFourierProduct_integral_frequency A ψ x y

/-- Multiplication by an integrable Fourier multiplier becomes a spatial convolution. -/
theorem fourierIntegralInv_mul_fourier {A ψ : Space → ℂ}
    (hA : Integrable A) (hψ : Integrable ψ) x :
    FourierTransform.fourierInv (fun ξ => A ξ * FourierTransform.fourier ψ ξ) x =
      ∫ y, FourierTransform.fourierInv A (x - y) * ψ y := by
  calc
    FourierTransform.fourierInv (fun ξ => A ξ * FourierTransform.fourier ψ ξ) x =
        ∫ ξ, ∫ y,
          fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y) := by
      rw [fourierInv_eq]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ =>
        ((fun (A ψ : Space → ℂ)
      (x ξ : Space) ↦ show (∫ y, fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
        fourierChar ⟪ξ, x⟫ • (A ξ * FourierTransform.fourier ψ ξ) by
            rw [fourier_eq]
            calc
              (∫ y, fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y)) =
                  ∫ y, fourierChar ⟪ξ, x⟫ •
                    (A ξ * (fourierChar (-⟪y, ξ⟫) • ψ y)) := by
                apply integral_congr_ae
                filter_upwards [] with y
                rw [(show fourierChar ⟪ξ, x - y⟫ =
                    fourierChar ⟪ξ, x⟫ * fourierChar (-⟪y, ξ⟫) by
                    rw [← fourierChar.map_add_eq_mul]
                    congr 1
                    rw [inner_sub_right, real_inner_comm y ξ]
                    ring), mul_smul]
                simp [Circle.smul_def, smul_eq_mul]
                ring
              _ = fourierChar ⟪ξ, x⟫ •
                  (A ξ * ∫ y, fourierChar (-⟪y, ξ⟫) • ψ y) := by
                simp [Circle.smul_def, smul_eq_mul, integral_const_mul]) A ψ x ξ).symm
    _ = ∫ y, ∫ ξ,
        fourierChar ⟪ξ, x - y⟫ • (A ξ * ψ y) :=
      integral_integral_swap (integrable_inverseFourierProduct hA hψ x)
    _ = ∫ y, FourierTransform.fourierInv A (x - y) * ψ y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y =>
        inverseFourierProduct_integral_frequency A ψ x y

end NavierStokesR3.Comparison
