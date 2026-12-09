module

public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.GCongr.Core
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open OrderedFinpartition

@[expose] public section

/-!
# A factorial-square bound for the partitions in Faà di Bruno's formula

The estimate is uniform in the order.  Extending a partition either creates a
singleton or increases one old part, so the factorial-square weight grows by
at most `(n + 1)^2 * (x + 2)`.  This avoids replacing every derivative in the
composition formula by the largest derivative bound.
-/

noncomputable section

open scoped BigOperators

namespace EulerGevreyComposition
open scoped BigOperators

variable {n : ℕ}

lemma sum_partSize (c : OrderedFinpartition n) :
    ∑ i, c.partSize i = n := by
  simpa [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr c.equivSigma

lemma sum_partSize_real (c : OrderedFinpartition n) :
    ∑ i, (c.partSize i : ℝ) = n := by
  exact_mod_cast sum_partSize c

def factorialProduct (c : OrderedFinpartition n) : ℝ :=
  ∏ i, ((c.partSize i).factorial : ℝ)

def partitionWeight (x : ℝ) (c : OrderedFinpartition n) : ℝ :=
  x^c.length * ((c.length.factorial : ℝ) * factorialProduct c)^2

def partitionSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, partitionWeight x c

lemma factorialProduct_extendLeft (c : OrderedFinpartition n) :
    factorialProduct c.extendLeft = factorialProduct c := by
  change (∏ i,
    (Nat.factorial (Fin.cons (α := fun _ => ℕ) 1 c.partSize i) : ℝ)) =
    ∏ i, ((c.partSize i).factorial : ℝ)
  rw [Fin.prod_univ_succ]
  simp

lemma factorialProduct_extendMiddle (c : OrderedFinpartition n) i :
    factorialProduct (c.extendMiddle i) =
      ((c.partSize i : ℝ) + 1) * factorialProduct c := by
  change (∏ j,
    ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      ((c.partSize i : ℝ) + 1) * ∏ j, ((c.partSize j).factorial : ℝ)
  rw [(show (fun j =>
      ((Function.update c.partSize i (c.partSize i+1) j).factorial : ℝ)) =
      fun j => (if j = i then (c.partSize i : ℝ) + 1 else 1) *
        ((c.partSize j).factorial : ℝ) by
      funext j
      by_cases h : j = i
      · subst j
        simp [Nat.factorial_succ]
      · simp [h]), Finset.prod_mul_distrib]
  simp

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The entire factorial-square Faà di Bruno partition sum has one fixed
exponential radius, independent of the differentiation order. -/
theorem partitionSum_le n x (hx : 0 ≤ x) :
    partitionSum n x ≤ (x+2)^n * (n.factorial : ℝ)^2 := by
  induction n with
  | zero =>
    simp [partitionSum, partitionWeight, factorialProduct,
      default_eq]
  | succ n ih =>
    calc
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x :=
        (show partitionSum (n+1) x ≤ ((n : ℝ) + 1)^2 * (x+2) * partitionSum n x by
            rw [(fun n x ↦ show partitionSum (n+1) x =
                  ∑ c,
                    (x * ((c.length : ℝ) + 1)^2 + ∑ i, ((c.partSize i : ℝ) + 1)^2) *
                      partitionWeight x c by
                unfold partitionSum
                rw [← (extendEquiv n).sum_comp]
                simp [Fintype.sum_sigma, Fintype.sum_option, extendEquiv_apply,
                  extend_none, extend_some,
                  (fun x (c : OrderedFinpartition n) ↦ show partitionWeight x c.extendLeft =
                      (x * ((c.length : ℝ) + 1)^2) * partitionWeight x c by
                      simp [partitionWeight, extendLeft_length,
                        factorialProduct_extendLeft, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                        Nat.cast_one]
                      ring), (fun x (c : OrderedFinpartition n) i ↦ show partitionWeight x (c.extendMiddle i) =
                      ((c.partSize i : ℝ) + 1)^2 * partitionWeight x c by
                      simp [partitionWeight, extendMiddle_length,
                        factorialProduct_extendMiddle]
                      ring), ← Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro c _
                ring), partitionSum, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro c _
            have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
            have hs : ((c.length : ℝ) + 1)^2 ≤ ((n : ℝ) + 1)^2 := by gcongr
            apply mul_le_mul_of_nonneg_right _ ((fun x hx c ↦ show 0 ≤ partitionWeight x c by
                unfold partitionWeight
                positivity) x hx c)
            calc
              _ ≤ x * ((n : ℝ) + 1)^2 + 2 * ((n : ℝ) + 1)^2 :=
                add_le_add (mul_le_mul_of_nonneg_left hs hx) ((fun c ↦ show ∑ i, ((c.partSize i : ℝ) + 1)^2 ≤ 2 * ((n : ℝ) + 1)^2 by
                    have hl : (c.length : ℝ) ≤ n := by exact_mod_cast c.length_le
                    calc
                      _ ≤ ∑ i, ((n : ℝ) + 1) * ((c.partSize i : ℝ) + 1) := by
                        apply Finset.sum_le_sum
                        intro i _
                        have hi : (c.partSize i : ℝ) ≤ n := by exact_mod_cast c.partSize_le i
                        linarith [mul_nonneg (sub_nonneg.2 hi) (show 0 ≤ (c.partSize i : ℝ) + 1 by positivity)]
                      _ = ((n : ℝ) + 1) * ((n : ℝ) + c.length) := by
                        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_partSize_real]
                        simp
                      _ ≤ _ := by nlinarith) c)
              _ = _ := by ring)
      _ ≤ ((n : ℝ) + 1)^2 * (x+2) * ((x+2)^n * (n.factorial : ℝ)^2) := by
        gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

end EulerGevreyComposition
