module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SetLike.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Simps
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc

@[expose] public section

/-! Exact finite graded identities for the literal packet residual. -/

noncomputable section

namespace EulerFiniteGrades

open Finset

variable {V W Q : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]

def evaluate (M : ℕ) (κ : ℝ) (u : ℕ → V) : V :=
  ∑ n ∈ range (M+1), κ^n • u n

def truncate (M : ℕ) (u : ℕ → V) (n : ℕ) : V := if n ≤ M then u n else 0

def convolution (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) (n : ℕ) : Q :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), if i+j=n then B (u i) (v j) else 0

theorem evaluate_add (M : ℕ) (κ : ℝ) (u v : ℕ → V) :
    evaluate M κ (fun n => u n+v n) = evaluate M κ u+evaluate M κ v := by
  simp only [evaluate, smul_add, sum_add_distrib]

theorem map_evaluate (M : ℕ) (κ : ℝ) (L : V →ₗ[ℝ] W) (u : ℕ → V) :
    L (evaluate M κ u) = evaluate M κ (fun n => L (u n)) := by
  simp only [evaluate, map_sum, map_smul]

/-- Bilinearity expands the actual finite evaluated packet into its exact grades. -/
theorem bilinear_evaluate (M : ℕ) (κ : ℝ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) :
    B (evaluate M κ u) (evaluate M κ v) = evaluate (2*M) κ (convolution M B u v) := by
  calc
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), κ^(i+j) • B (u i) (v j) := by
      simp only [evaluate, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_sum, smul_smul, pow_add]
      rw [sum_comm]
      simp only [mul_comm]
    _ = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
        ∑ n ∈ range (2*M+1), κ^n • (if i+j=n then B (u i) (v j) else 0) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      have hmem : i+j ∈ range (2*M+1) := by
        simp only [mem_range] at hi hj ⊢
        omega
      simp only [smul_ite, smul_zero, sum_ite_eq, hmem, ite_true]
    _ = evaluate (2*M) κ (convolution M B u v) := by
      symm
      unfold evaluate convolution
      simp only [smul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

theorem convolution_above (M n : ℕ) (hn : 2*M < n)
    (B : V →ₗ[ℝ] W →ₗ[ℝ] Q) (u : ℕ → V) (v : ℕ → W) :
    convolution M B u v n = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hne : i+j ≠ n := by
    simp only [mem_range] at hi hj
    omega
  exact ite_eq_right hne

theorem convolution_zero (M : ℕ) (B : V →ₗ[ℝ] W →ₗ[ℝ] Q)
    (u : ℕ → V) (v : ℕ → W) (hu : u 0 = 0) : convolution M B u v 0 = 0 := by
  unfold convolution
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases h : i+j=0
  · have hi : i=0 := by omega
    rw [ite_eq_left h, hi, hu, map_zero, LinearMap.zero_apply]
  · exact ite_eq_right h

/-- A vanishing constant term justifies the fast derivative's inverse power of κ. -/
theorem inverse_evaluate (M : ℕ) (κ : ℝ) (hκ : κ ≠ 0) (u : ℕ → V) (hu : u 0=0) :
    κ⁻¹ • evaluate M κ u = ∑ n ∈ range M, κ^n • u (n+1) := by
  rw [evaluate, sum_range_succ']
  simp only [pow_zero, one_smul, hu, add_zero, smul_sum, smul_smul]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [pow_succ]
  field_simp [hκ]

/-- Exact cancellation of low grades leaves only the literal finite high-grade tail. -/
theorem evaluate_eq_tail (M K : ℕ) (hK : K ≤ M+1) (κ : ℝ) (u : ℕ → V)
    (hzero : ∀ n < K, u n = 0) :
    evaluate M κ u = ∑ n ∈ Ico K (M+1), κ^n • u n := by
  have hz : ∑ n ∈ range K, κ^n • u n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hzero n (mem_range.mp hn), smul_zero]
  have h := sum_range_add_sum_Ico (fun n => κ^n • u n) hK
  rw [hz, zero_add] at h
  exact h.symm

end EulerFiniteGrades
