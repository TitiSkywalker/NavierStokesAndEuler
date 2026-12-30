module
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Batteries.Data.MLList.Basic
import Batteries.Lean.Expr
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.Echelon.Core
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Bounds for the surviving grades of the actual finite packet residual. -/

noncomputable section

namespace EulerPacketTailBound

open Finset

theorem sum_geometric_le_two (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) (N : ℕ) :
    (∑ i ∈ range N, q^i) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← sum_mul]
      have h := mul_le_mul_of_nonneg_right ih hq
      linarith

theorem sum_geometric_Ico_le (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1/2) (a b : ℕ) :
    (∑ i ∈ Ico a b, q^i) ≤ 2*q^a := by
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_le_two q hq hqhalf (b-a))
    (pow_nonneg hq a)).trans_eq (mul_comm _ _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end EulerPacketTailBound
