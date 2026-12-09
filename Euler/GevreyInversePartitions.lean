module

public import Euler.GevreyCompositionPartitions
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Tactic.CancelDenoms.Core

@[expose] public section

/-!
# A shifted partition estimate for a differential equation

For the relation `DY = A ∘ Y`, the useful induction controls the order-`j`
derivative of `Y` by `(j-1)!²`.  With those inner weights the normalized
Faà di Bruno partition sum stays bounded at every positive order, provided
its scalar argument is at most one half.
-/

noncomputable section

open scoped BigOperators

namespace EulerGevreyComposition
open scoped BigOperators

variable {n : ℕ}

def predecessorFactorialProduct (c : OrderedFinpartition n) : ℝ :=
  ∏ i, ((c.partSize i - 1).factorial : ℝ)

def predecessorPartitionWeight (x : ℝ) (c : OrderedFinpartition n) : ℝ :=
  x^c.length * ((c.length.factorial : ℝ) * predecessorFactorialProduct c)^2

def predecessorPartitionSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, predecessorPartitionWeight x c

/-- Unlike the unshifted weights, these weights have a uniformly bounded
normalized sum on the scalar interval `[0, 1/2]`. -/
theorem predecessorPartitionSum_le (n : ℕ) (hn : 0 < n)
    (x : ℝ) (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    predecessorPartitionSum n x ≤ x * (n.factorial : ℝ)^2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    simp [predecessorPartitionSum, predecessorPartitionWeight,
      predecessorFactorialProduct, OrderedFinpartition.default_eq]
  | succ m ih =>
    calc
      _ ≤ ((m+1 : ℕ) + 1 : ℝ)^2 * predecessorPartitionSum (m+1) x :=
        (fun (n : ℕ) (hn : 0 < n) ↦ show predecessorPartitionSum (n+1) x ≤
     ((n : ℝ) + 1)^2 * predecessorPartitionSum n x by
            rw [(fun (n : ℕ) (x : ℝ) ↦ show predecessorPartitionSum (n+1) x =
                  ∑ c : OrderedFinpartition n,
                    (x * ((c.length : ℝ) + 1)^2 + ∑ i, (c.partSize i : ℝ)^2) *
                      predecessorPartitionWeight x c by
                unfold predecessorPartitionSum
                rw [← (OrderedFinpartition.extendEquiv n).sum_comp]
                simp only [Fintype.sum_sigma, Fintype.sum_option, OrderedFinpartition.extendEquiv_apply,
                  OrderedFinpartition.extend_none, OrderedFinpartition.extend_some,
                  (fun (x : ℝ) (c : OrderedFinpartition n) ↦ show predecessorPartitionWeight x c.extendLeft =
                      (x * ((c.length : ℝ) + 1)^2) * predecessorPartitionWeight x c by
                      simp only [predecessorPartitionWeight, OrderedFinpartition.extendLeft_length,
                        (fun (c : OrderedFinpartition n) ↦ show predecessorFactorialProduct c.extendLeft = predecessorFactorialProduct c by
                            change (∏ i : Fin (c.length+1),
                              (Nat.factorial (Fin.cons (α := fun _ => ℕ) 1 c.partSize i - 1) : ℝ)) =
                                ∏ i : Fin c.length, ((c.partSize i - 1).factorial : ℝ)
                            rw [Fin.prod_univ_succ]
                            simp), Nat.factorial_succ, Nat.cast_mul,
                        Nat.cast_add, Nat.cast_one]
                      ring), (fun (x : ℝ) (c : OrderedFinpartition n)
                    (i : Fin c.length) ↦ show predecessorPartitionWeight x (c.extendMiddle i) =
                      (c.partSize i : ℝ)^2 * predecessorPartitionWeight x c by
                      simp only [predecessorPartitionWeight, OrderedFinpartition.extendMiddle_length,
                        (fun (c : OrderedFinpartition n)
                          (i : Fin c.length) ↦ show predecessorFactorialProduct (c.extendMiddle i) =
                            (c.partSize i : ℝ) * predecessorFactorialProduct c by
                            change (∏ j : Fin c.length,
                              ((Function.update c.partSize i (c.partSize i+1) j - 1).factorial : ℝ)) =
                                (c.partSize i : ℝ) * ∏ j : Fin c.length, ((c.partSize j - 1).factorial : ℝ)
                            rw [(show (fun j : Fin c.length =>
                                ((Function.update c.partSize i (c.partSize i+1) j - 1).factorial : ℝ)) =
                                fun j => (if j = i then (c.partSize i : ℝ) else 1) *
                                  ((c.partSize j - 1).factorial : ℝ) by
                                funext j
                                by_cases h : j = i
                                · subst j
                                  simp only [Function.update_self, Nat.add_sub_cancel, ite_true]
                                  exact_mod_cast (Nat.mul_factorial_pred (c.partSize_pos i).ne').symm
                                · simp [h]), Finset.prod_mul_distrib]
                            simp)]
                      ring),
                  ← Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro c _
                ring), predecessorPartitionSum, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro c _
            apply mul_le_mul_of_nonneg_right _ ((fun (x : ℝ) (hx : 0 ≤ x)
                (c : OrderedFinpartition n) ↦ show 0 ≤ predecessorPartitionWeight x c by
                unfold predecessorPartitionWeight
                positivity) x hx c)
            have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hprod := mul_le_mul_of_nonneg_right
              (show (c.length : ℝ)+1 ≤ 2*n by linarith)
              (show 0 ≤ (c.length : ℝ)+1 by positivity)
            have hscalar := mul_le_mul_of_nonneg_right hxhalf (sq_nonneg ((c.length : ℝ)+1))
            have hs := (fun (c : OrderedFinpartition n) ↦ show ∑ i, (c.partSize i : ℝ)^2 ≤ ((n : ℝ) - c.length + 1) * n by
                calc
                  _ ≤ ∑ i, ((n : ℝ) - c.length + 1) * (c.partSize i : ℝ) := by
                    apply Finset.sum_le_sum
                    intro i _
                    have h : (c.partSize i : ℝ) + c.length ≤ (n : ℝ) + 1 := by
                      exact_mod_cast (fun (c : OrderedFinpartition n) (i : Fin c.length) ↦ show c.partSize i + c.length ≤ n + 1 by
                          have hs : (∑ j : Fin c.length, (c.partSize j - 1)) + c.length = n := by
                            simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                              Fintype.card_fin, smul_eq_mul, mul_one] using (show ∑ j : Fin c.length, (c.partSize j - 1 + 1) = n by simpa only [Nat.sub_add_cancel (c.partSize_pos _)] using sum_partSize c)
                          have hi : c.partSize i - 1 ≤ ∑ j : Fin c.length, (c.partSize j - 1) :=
                            Finset.single_le_sum (fun j _ => Nat.zero_le (c.partSize j - 1)) (Finset.mem_univ i)
                          have hp := c.partSize_pos i
                          omega) c i
                    have hmul := mul_le_mul_of_nonneg_right
                      (show (c.partSize i : ℝ) ≤ (n : ℝ) - c.length + 1 by linarith)
                      (show 0 ≤ (c.partSize i : ℝ) by positivity)
                    linarith
                  _ = _ := by rw [← Finset.mul_sum, sum_partSize_real]) c
            linarith) (m+1) (by omega)
      _ ≤ ((m+1 : ℕ) + 1 : ℝ)^2 * (x * ((m+1).factorial : ℝ)^2) := mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg _)
      _ = _ := by
        change ((m+1 : ℕ) + 1 : ℝ)^2 * (x * ((m+1).factorial : ℝ)^2) =
          x * (((m+1)+1).factorial : ℝ)^2
        rw [Nat.factorial_succ (m+1), Nat.cast_mul]
        push_cast
        ring

end EulerGevreyComposition
