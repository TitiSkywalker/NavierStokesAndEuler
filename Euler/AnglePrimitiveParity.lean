module
public import Euler.AngleMeanZeroPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Euler.TerminalTimePrimitive
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The normalized angular primitive reverses joint reflection parity. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Reflection of the argument contributes one minus sign to a primitive. -/
theorem primitive_reflection (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ=0) :
    primitive P (fun θ => -f (-θ))=fun θ => primitive P f (-θ) := by
  symm
  apply primitive_unique P hP (fun θ => -f (-θ)) (hf.comp continuous_neg).neg
  · intro θ
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (primitive_hasDerivAt P f hf (-θ)).scomp θ ((hasDerivAt_id θ).neg)
  · rw [intervalIntegral.integral_comp_neg, neg_zero]
    have h := (primitive_periodic P f hf hper hmean).intervalIntegral_add_eq (-P) 0
    simp only [neg_add_cancel, zero_add] at h
    exact h.trans (primitive_mean_zero P hP f hf)

end EulerAngleMeanZeroPrimitive
