module

public import NavierStokes.R3.RieszSymbolRegularity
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.FunProp.Elab
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import NavierStokes.R3.ComparisonFourierSetup
open FourierTransform

@[expose] public section

/-!
# Heat multipliers for the double Riesz transform

The Fourier convention has a factor `2 * π` in the character.  Consequently the
heat semigroup has multiplier `exp (-4 * π² * s * ‖ξ‖²)`.  Integrating its second
spatial derivative over positive time recovers the double Riesz multiplier.
-/


noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace NavierStokesR3.Comparison
open scoped RealInnerProductSpace

open ProblemStatement

theorem realAlgebraMap_apply r : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl

/-- The Fourier multiplier of a second derivative of the heat semigroup. -/
def heatSecondSymbol (s : ℝ) (i j : Fin 3) (ξ : Space) : ℝ :=
  -(4 * Real.pi ^ 2 * (ξ i * ξ j)) *
    Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s)

@[simp] theorem heatSecondSymbol_zero s i j :
    heatSecondSymbol s i j 0 = 0 := by
  simp [heatSecondSymbol]

/-- Integrating the heat second-derivative multiplier gives the double Riesz symbol. -/
theorem integral_heatSecondSymbol i j ξ :
    (∫ s in Ioi 0, heatSecondSymbol s i j ξ) = rieszSymbol i j ξ := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp [rieszSymbol]
  · have hA : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
      positivity
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hB : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
    simp only [heatSecondSymbol]
    rw [integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hA)]
    simp only [mul_zero, Real.exp_zero]
    unfold rieszSymbol
    field_simp

/-- A second derivative of the heat evolution, expressed in frequency space. -/
def heatSecondTest (s : ℝ) (i j : Fin 3) (ψ : ComplexTest) : Space → ℂ :=
  fourierInv (fun ξ =>
    (heatSecondSymbol s i j ξ : ℂ) * (fourierCLE ℂ ComplexTest ψ) ξ)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem heatSecondTest_eq_integral s i j
    ψ x :
    heatSecondTest s i j ψ x =
      ∫ ξ, heatSecondSymbol s i j ξ •
        (Real.fourierChar ⟪ξ, x⟫ • (fourierCLE ℂ ComplexTest ψ) ξ) := by
  rw [heatSecondTest, Real.fourierInv_eq]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp [Circle.smul_def, smul_eq_mul, Algebra.smul_def, realAlgebraMap_apply]
  ring

theorem integrable_heatFourierProduct i j ψ
    x :
    Integrable (fun p => heatSecondSymbol p.2 i j p.1 •
      (Real.fourierChar ⟪p.1, x⟫ • (fourierCLE ℂ ComplexTest ψ) p.1))
      ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
  let ψhat : ComplexTest := fourierCLE ℂ ComplexTest ψ
  have hm : AEStronglyMeasurable (fun p =>
      heatSecondSymbol p.2 i j p.1 • (Real.fourierChar ⟪p.1, x⟫ • ψhat p.1))
      ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioi 0))) :=
    ((show Continuous (fun p => heatSecondSymbol p.2 i j p.1) by
        unfold heatSecondSymbol
        fun_prop).smul ((Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_const)).smul (ψhat.continuous.comp continuous_fst)) : Continuous (fun p : Space × ℝ => heatSecondSymbol p.2 i j p.1 •
      (Real.fourierChar ⟪p.1, x⟫ • ψhat p.1))).aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · have hA (ξ : Space) : Integrable
        (fun s => heatSecondSymbol s i j ξ •
          (Real.fourierChar ⟪ξ, x⟫ • ψhat ξ))
        ((volume : Measure ℝ).restrict (Ioi 0)) :=
      ((fun ξ ↦ show IntegrableOn (heatSecondSymbol · i j ξ) (Ioi 0) by
          by_cases hξ : ξ = 0
          · aesop
          · have hB : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
              positivity
            exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hB) 0).const_mul _) ξ).smul_const
        (Real.fourierChar ⟪ξ, x⟫ • ψhat ξ)
    exact Filter.Eventually.of_forall hA
  · refine ψhat.integrable.norm.mono' hm.norm.integral_prod_right' ?_
    filter_upwards [] with ξ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_smul, Circle.norm_smul, integral_mul_const,
      (fun (i j : Fin 3) ξ ↦ show (∫ s in Ioi 0, ‖heatSecondSymbol s i j ξ‖) = ‖rieszSymbol i j ξ‖ by
          rw [← integral_heatSecondSymbol i j ξ]
          simp only [heatSecondSymbol, norm_mul, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), integral_const_mul]
          rw [abs_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)])]
    exact mul_le_of_le_one_left (norm_nonneg _) (RieszTestOperators.norm_rieszSymbol_le i j ξ)

/-- The positive-time representation converges absolutely at each spatial point. -/
theorem integrableOn_heatSecondTest i j ψ x :
    IntegrableOn (heatSecondTest · i j ψ x) (Ioi 0) := by
  apply (integrable_heatFourierProduct i j ψ x).integral_prod_right.congr
  exact Filter.Eventually.of_forall fun s => (heatSecondTest_eq_integral s i j ψ x).symm

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The actual double Riesz test operator is the positive-time heat integral. -/
theorem rieszTest_eq_integral_heatSecondTest i j ψ x :
    rieszTest i j ψ x = ∫ s in Ioi 0, heatSecondTest s i j ψ x := by
  calc
    rieszTest i j ψ x = ∫ ξ, ∫ s in Ioi 0,
        heatSecondSymbol s i j ξ •
          (Real.fourierChar ⟪ξ, x⟫ • (fourierCLE ℂ ComplexTest ψ) ξ) := by
      rw [rieszTest, Real.fourierInv_eq]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [integral_smul_const, integral_heatSecondSymbol]
      simp [Circle.smul_def, smul_eq_mul, Algebra.smul_def, realAlgebraMap_apply]
      ring
    _ = ∫ s in Ioi 0, ∫ ξ, heatSecondSymbol s i j ξ •
        (Real.fourierChar ⟪ξ, x⟫ • (fourierCLE ℂ ComplexTest ψ) ξ) :=
      integral_integral_swap (integrable_heatFourierProduct i j ψ x)
    _ = ∫ s in Ioi 0, heatSecondTest s i j ψ x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => (heatSecondTest_eq_integral s i j ψ x).symm

end NavierStokesR3.Comparison
