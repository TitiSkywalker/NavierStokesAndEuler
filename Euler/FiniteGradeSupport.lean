module

public import Euler.FiniteGradeAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! Degree bounds and the exact shift caused by a fast derivative. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [Module ℝ V] in
@[simp] theorem truncate_of_le M n (u : ℕ → V) (hn : n ≤ M) :
    truncate M u n = u n := ite_eq_left hn

omit [Module ℝ V] in
@[simp] theorem truncate_of_gt M n (u : ℕ → V) (hn : M < n) :
    truncate M u n = 0 := ite_eq_right (not_le.2 hn)

theorem evaluate_extend M N (hMN : M ≤ N) κ (u : ℕ → V)
    (hu : ∀ n, M < n → u n=0) : evaluate N κ u = evaluate M κ u := by
  have h := sum_range_add_sum_Ico (fun n => κ^n • u n) (Nat.add_le_add_right hMN 1)
  rw [(show ∑ n ∈ Ico (M+1) (N+1), κ^n • u n = 0 by
      apply sum_eq_zero
      intro n hn
      rw [hu n (by have h := (mem_Ico.1 hn).1; omega), smul_zero]), add_zero] at h
  exact h.symm

theorem evaluate_truncate M κ (u : ℕ → V) :
    evaluate M κ (truncate M u) = evaluate M κ u := by
  apply sum_congr rfl
  intro n hn
  rw [truncate_of_le M n u (by have h := mem_range.1 hn; omega)]

theorem evaluate_truncate_extend M N (hMN : M ≤ N) κ (u : ℕ → V) :
    evaluate N κ (truncate M u) = evaluate M κ u :=
  (evaluate_extend M N hMN κ (truncate M u) (fun n hn => truncate_of_gt M n u hn)).trans
    (evaluate_truncate M κ u)

def shiftDown (M : ℕ) (u : ℕ → V) (n : ℕ) : V := truncate M u (n+1)

omit [Module ℝ V] in
theorem shiftDown_above M n (u : ℕ → V) (hn : M ≤ n) : shiftDown M u n = 0 :=
  truncate_of_gt M (n+1) u (by omega)

theorem inverse_evaluate_shiftDown M κ (hκ : κ ≠ 0)
    (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate M κ (shiftDown M u) := by
  rw [inverse_evaluate M κ hκ u hu, evaluate, sum_range_succ, shiftDown_above M M u le_rfl, smul_zero, add_zero]
  apply sum_congr rfl
  intro n hn
  rw [shiftDown, truncate_of_le M (n+1) u (by have h := mem_range.1 hn; omega)]

theorem inverse_evaluate_shiftDown_extend M N (hMN : M ≤ N)
    κ (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = evaluate N κ (shiftDown M u) := by grind [inverse_evaluate_shiftDown, evaluate_extend, shiftDown_above]

end EulerFiniteGrades
