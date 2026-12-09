module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Measurability.Init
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
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Monotonicity.Lemmas
open Polynomial

@[expose] public section

/-! A fixed polynomial has one uniform power bound on the whole range
x ≥ 1. This extracts an actual degree and constant for scalar cost formulas. -/

noncomputable section

namespace EulerPolynomialCost

def coefficientCost (p : Polynomial ℝ) : ℝ := 1+∑ n ∈ p.support, |p.coeff n|

theorem coefficientCost_pos p : 0 < coefficientCost p := by
  unfold coefficientCost
  positivity

theorem eval_bound p x (hx : 1 ≤ x) :
    |p.eval x| ≤ coefficientCost p*x^p.natDegree := by
  classical
  rw [eval_eq_sum,sum]
  calc
    _ ≤ ∑ n ∈ p.support, |p.coeff n*x^n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ p.support, |p.coeff n| * x^p.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) n)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (le_natDegree_of_ne_zero (mem_support_iff.1 hn)))
        (abs_nonneg _)
    _ = (∑ n ∈ p.support, |p.coeff n|)*x^p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ coefficientCost p*x^p.natDegree :=
      mul_le_mul_of_nonneg_right (by unfold coefficientCost; linarith)
        (pow_nonneg (zero_le_one.trans hx) _)

end EulerPolynomialCost
