module
public import Euler.MeanLocalL2Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Integrating the source's different lower bounds inside and outside the core. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerLiftedPressure
open scoped NNReal

theorem localized_coefficient_lower (M : Space → Space →L[ℝ] Space)
    (hM : AEStronglyMeasurable M volume) (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    (s : Set Space) (hs : MeasurableSet s) (Be Bc : ℝ) (hBe : 0 ≤ Be)
    (hext : ∀ x, x ∉ s → ∀ v : Space, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, x ∈ s → ∀ v : Space, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (z : L2) :
    -Be * ‖z‖^2 - Bc * localL2Energy s z ≤
      ⟪coefficientOperator M hM C hC z, z⟫_ℝ := by
  have hi := integrable_norm_sq_L2 z
  have his := hi.indicator hs
  have hieq : (∫ x, -Be * ‖z x‖^2 - Bc * s.indicator (fun y => ‖z y‖^2) x) =
      -Be * ‖z‖^2 - Bc * localL2Energy s z := by
    rw [integral_sub (hi.const_mul (-Be)) (his.const_mul Bc), integral_const_mul,
      integral_const_mul, integral_indicator hs, integral_norm_sq_L2]
    rfl
  rw [← hieq, MeasureTheory.L2.inner_def]
  apply integral_mono_ae ((hi.const_mul (-Be)).sub (his.const_mul Bc))
    (MeasureTheory.L2.integrable_inner (coefficientOperator M hM C hC z) z)
  filter_upwards [coefficientOperator_ae M hM C hC z] with x hx
  change -Be * ‖z x‖^2 - Bc * s.indicator (fun y => ‖z y‖^2) x ≤
    ⟪(coefficientOperator M hM C hC z) x, z x⟫_ℝ
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    have H := hcore x hxs (z x)
    linarith only [H, mul_nonneg hBe (sq_nonneg ‖z x‖)]
  · rw [Set.indicator_of_notMem hxs, mul_zero, sub_zero]
    exact hext x hxs (z x)

end EulerMeanHarmonic
