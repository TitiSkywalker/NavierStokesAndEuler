module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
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
public import Init.Grind.Homo.Fin
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.IsApply
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SProd
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Operations
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Util.Notation3
open ContinuousLinearMap

@[expose] public section

/-!
# Rational auxiliary slots separated under bounded covering powers

This file constructs the rational centers required in Lemma 8.3 for the
specific covering matrix `J = [[3,1],[1,5]]`. The centers are explicit.
Finite-dimensional continuity then gives a single positive rectangle radius,
including padding and injectivity modulo the integer lattice.
-/

noncomputable section

namespace NavierStokes.SlotGeometry

open Set
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- The actual integer covering matrix from the manuscript. -/
def cover : Plane →L[ℝ] Plane :=
  (3 • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ).prod
    (fst ℝ ℝ ℝ + 5 • snd ℝ ℝ ℝ)

@[simp] theorem cover_apply x :
    cover x = (3 * x.1 + x.2, x.1 + 5 * x.2) := by
  simp [cover]

theorem norm_cover_pow_le n x :
    ‖(cover ^ n) x‖ ≤ (6 : ℝ) ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, pow_succ']
      calc
        ‖cover ((cover ^ n) x)‖ ≤ 6 * ‖(cover ^ n) x‖ := (fun x ↦ show ‖cover x‖ ≤ 6 * ‖x‖ by
            have hx : |x.1| ≤ ‖x‖ := le_max_left _ _
            have hy : |x.2| ≤ ‖x‖ := le_max_right _ _
            rw [cover_apply]
            change max |3 * x.1 + x.2| |x.1 + 5 * x.2| ≤ 6 * ‖x‖
            apply max_le
            · grind [abs_mul, abs_add_le, norm_nonneg]
            · calc
                |x.1 + 5 * x.2| ≤ |x.1| + |5 * x.2| := abs_add_le _ _
                _ ≤ 6 * ‖x‖ := by rw [abs_mul]; norm_num; linarith) _
        _ ≤ 6 * ((6 : ℝ) ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring

theorem cover_pow_positive n x (hx : 0 < x.1) (hy : 0 ≤ x.2) :
    0 < ((cover ^ n) x).1 ∧ 0 ≤ ((cover ^ n) x).2 := by
  induction n with
  | zero => exact And.intro hx hy
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, cover_apply]
      dsimp
      constructor <;> linarith [ih.1, ih.2]

theorem cover_pow_second_positive {n} (hn : 0 < n) x
    (hx : 0 < x.1) (hy : 0 ≤ x.2) : 0 < ((cover ^ n) x).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp := cover_pow_positive k x hx hy
  rw [pow_succ', _root_.mul_apply_eq_comp, cover_apply]
  dsimp
  linarith [hp.1, hp.2]

def denominator (m D : ℕ) : ℝ := ((m : ℝ) + 1) * (6 : ℝ) ^ D

theorem denominator_pos m D : 0 < denominator m D := by
  unfold denominator
  positivity

/-- Explicit rational centers: they lie on the horizontal line `Y₂=0`. -/
def center (m D : ℕ) (i : Fin m) : Plane :=
  (((i.val : ℝ) + 1) / denominator m D, 0)

theorem center_first_pos m D i : 0 < (center m D i).1 := div_pos (by positivity) (denominator_pos m D)

def lattice : Set Plane := (range (Int.cast : ℤ → ℝ)) ×ˢ (range (Int.cast : ℤ → ℝ))

/-- Equality on the torus, stated on its universal cover. -/
def torusEq (x y : Plane) : Prop := x - y ∈ lattice

theorem lattice_norm_lt_one {x} (hx : x ∈ lattice) (hn : ‖x‖ < 1) : x = 0 := by
  rcases hx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hx1 : |x.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hn
  have hx2 : |x.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hn
  rw [← ha] at hx1
  rw [← hb] at hx2
  apply Prod.ext
  · simpa [(show a = 0 by
      have : |a| < (1 : ℤ) := by exact_mod_cast hx1
      have := abs_lt.1 this
      omega)] using ha.symm
  · simpa [(show b = 0 by
      have : |b| < (1 : ℤ) := by exact_mod_cast hx2
      have := abs_lt.1 this
      omega)] using hb.symm

theorem cover_center_norm_lt_one m D i n (hn : n ≤ D) :
    ‖(cover ^ n) (center m D i)‖ < 1 := by
  calc
    ‖(cover ^ n) (center m D i)‖ ≤ (6 : ℝ) ^ n * ‖center m D i‖ := norm_cover_pow_le _ _
    _ ≤ (6 : ℝ) ^ D * ‖center m D i‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _)
    _ < 1 := (show (6 : ℝ) ^ D * ‖center m D i‖ < 1 by
        rw [(fun (m D : ℕ) i ↦ show ‖center m D i‖ = (center m D i).1 by
            change max |(center m D i).1| |(0 : ℝ)| = (center m D i).1
            rw [abs_zero, abs_of_pos (center_first_pos m D i),
              max_eq_left (center_first_pos m D i).le])]
        rw [(show (6 : ℝ) ^ D * (center m D i).1 = ((i.val : ℝ) + 1) / ((m : ℝ) + 1) by
            unfold center denominator
            dsimp
            field_simp)]
        apply (div_lt_one (by positivity : 0 < (m : ℝ) + 1)).2
        exact_mod_cast Nat.add_lt_add_right i.isLt 1)

/-- Closed rectangles in the product supremum norm. -/
def rectangle (c : Plane) (r : ℝ) : Set Plane := {x | ‖x - c‖ ≤ r}

def separationOffsets (m D : ℕ) (n : Fin (D + 1)) (i j : Fin m) :
    Set (Plane × Plane) :=
  if 0 < n.val ∨ i ≠ j then
    {e | ¬ torusEq ((cover ^ n.val) (center m D i + e.1)) (center m D j + e.2)}
  else univ

def injectiveOffsets (n : ℕ) : Set (Plane × Plane) :=
  {e | ‖(cover ^ n) (e.1 - e.2)‖ < 1}

def safeOffsets (m D : ℕ) : Set (Plane × Plane) :=
  (⋂ n : Fin (D + 1), injectiveOffsets n.val) ∩
    (⋂ n, ⋂ i, ⋂ j, separationOffsets m D n i j)

theorem torusEq_symm {x y} (h : torusEq x y) : torusEq y x := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨⟨-a, ?_⟩, ⟨-b, ?_⟩⟩ <;> aesop

theorem cover_pow_torusEq n {x y} (h : torusEq x y) :
    torusEq ((cover ^ n) x) ((cover ^ n) y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
      exact (fun {x y : Plane} h ↦ show torusEq (cover x) (cover y) by
          rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          refine ⟨⟨3 * a + b, ?_⟩, ⟨a + 5 * b, ?_⟩⟩ <;> push_cast
          · simp [Prod.fst_sub, cover_apply]
            dsimp at ha hb ⊢
            linarith
          · simp [Prod.snd_sub, cover_apply]
            dsimp at ha hb ⊢
            linarith) ih

/-- All periodically reindexed copies of a native slot, on the absolute lift. -/
def liftedSupport (level : ℕ) (slot : Set Plane) : Set Plane :=
  {Y | ∃ x ∈ slot, torusEq ((cover ^ level) Y) x}

/-- A rectangle in any two prescribed auxiliary directions. -/
def orientedRectangle (c a b : Plane) (r : ℝ) : Set Plane :=
  {x | ∃ ξ η, |ξ| ≤ r ∧ |η| ≤ r ∧ x = c + ξ • a + η • b}

/-- In particular this applies to the manuscript's two eigendirections.
The same coordinate radius works for all colors, levels, and padded slots. -/
theorem exists_oriented_slots m D a b :
    ∃ r, 0 < r ∧
      (∀ level n, n ≤ D → ∀ i j, 0 < n ∨ i ≠ j →
        Disjoint (liftedSupport level (orientedRectangle (center m D i) a b (2 * r)))
          (liftedSupport (level + n) (orientedRectangle (center m D j) a b (2 * r)))) ∧
      (∀ n ≤ D, ∀ i,
        ∀ x ∈ orientedRectangle (center m D i) a b (2 * r),
        ∀ y ∈ orientedRectangle (center m D i) a b (2 * r),
          torusEq ((cover ^ n) x) ((cover ^ n) y) → x = y) := by
  obtain ⟨R, hR, hD, hG⟩ := (show ∃ r, 0 < r ∧
   (∀ n ≤ D, ∀ i j, 0 < n ∨ i ≠ j →
   ∀ x ∈ rectangle (center m D i) (2 * r),
   ∀ y ∈ rectangle (center m D j) (2 * r), ¬ torusEq ((cover ^ n) x) y) ∧
   (∀ n ≤ D, ∀ i,
   ∀ x ∈ rectangle (center m D i) (2 * r),
   ∀ y ∈ rectangle (center m D i) (2 * r),
   torusEq ((cover ^ n) x) ((cover ^ n) y) → x = y) by
      obtain ⟨r, hr, hA⟩ := (show ∃ r, 0 < r ∧ ∀ e,
       ‖e.1‖ ≤ 2 * r → ‖e.2‖ ≤ 2 * r → e ∈ safeOffsets m D by
          obtain ⟨ε, hε, hF⟩ := Metric.isOpen_iff.1 ((show IsOpen (safeOffsets m D) by
              apply IsOpen.inter
              · exact isOpen_iInter_of_finite (fun n => (fun n ↦ show IsOpen (injectiveOffsets n) by
                        apply isOpen_lt _ continuous_const
                        exact (((cover ^ n).continuous).comp (continuous_fst.sub continuous_snd)).norm) n.val)
              · apply isOpen_iInter_of_finite
                intro n
                apply isOpen_iInter_of_finite
                intro i
                exact isOpen_iInter_of_finite (fun j => (fun (m D : ℕ) n (i j : Fin m) ↦ show IsOpen (separationOffsets m D n i j) by
                    unfold separationOffsets
                    split_ifs
                    · have hc : Continuous (fun e : Plane × Plane =>
                                (cover ^ n.val) (center m D i + e.1) - (center m D j + e.2)) :=
                              (((cover ^ n.val).continuous).comp (continuous_const.add continuous_fst)).sub
                                (continuous_const.add continuous_snd)
                      exact ((Int.isClosedEmbedding_coe_real.isClosed_range.prod Int.isClosedEmbedding_coe_real.isClosed_range : IsClosed lattice).preimage hc).isOpen_compl
                    · exact isOpen_univ) m D n i j)))
            (0 : Plane × Plane) ((show (0 : Plane × Plane) ∈ safeOffsets m D by
                constructor <;> apply mem_iInter.2 <;> intro n
                · simp [injectiveOffsets]
                · apply mem_iInter.2
                  intro i
                  apply mem_iInter.2
                  intro j
                  by_cases hh : 0 < n.val ∨ i ≠ j
                  · rw [separationOffsets, ite_eq_left hh]
                    simpa [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, add_zero] using
                      (fun (m D : ℕ) (i j : Fin m) n (hn : n ≤ D)
                    (hij : 0 < n ∨ i ≠ j) ↦ show ¬ torusEq ((cover ^ n) (center m D i)) (center m D j) by
                          intro h
                          have hi := cover_pow_positive n (center m D i) (center_first_pos m D i) le_rfl
                          have heq := (fun {x y : Plane} hxy
                              (hx1 : 0 ≤ x.1) (hx2 : 0 ≤ x.2) (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2)
                              (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) ↦ show x = y by
                              have hJ : x.1 < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hx
                              have hK : x.2 < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_right _ _)) hx
                              have hL : y.1 < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_left _ _)) hy
                              have hM : y.2 < 1 := lt_of_le_of_lt (le_trans (le_abs_self _) (le_max_right _ _)) hy
                              apply sub_eq_zero.1
                              apply lattice_norm_lt_one hxy
                              change max |x.1 - y.1| |x.2 - y.2| < 1
                              rw [max_lt_iff, abs_lt, abs_lt]
                              constructor <;> constructor <;> linarith) h hi.1.le hi.2 (center_first_pos m D j).le le_rfl
                            (cover_center_norm_lt_one m D i n hn) (cover_center_norm_lt_one m D j 0 (Nat.zero_le D) : ‖center m D j‖ < 1)
                          rcases hij with hH | hne
                          · have hp := cover_pow_second_positive hH (center m D i) (center_first_pos m D i) le_rfl
                            rw [heq] at hp
                            exact (lt_irrefl 0) hp
                          · by_cases hn0 : n = 0
                            · subst n
                              exact hne ((show Function.Injective (center m D) by
                                  intro i j h
                                  have h1 := congrArg Prod.fst h
                                  change ((i.val : ℝ) + 1) / denominator m D =
                                    ((j.val : ℝ) + 1) / denominator m D at h1
                                  apply Fin.ext
                                  exact_mod_cast (add_right_cancel ((div_left_inj' (ne_of_gt (denominator_pos m D))).1 h1))) (heq))
                            · have hp := cover_pow_second_positive (Nat.pos_of_ne_zero hn0)
                                      (center m D i) (center_first_pos m D i) le_rfl
                              rw [heq] at hp
                              exact (lt_irrefl 0) hp) m D i j n.val (Nat.le_of_lt_succ n.isLt) hh
                  · rw [separationOffsets, ite_eq_right hh]
                    exact mem_univ _))
          refine ⟨ε / 4, by linarith, ?_⟩
          intro e he1 he2
          apply hF
          rw [Metric.mem_ball, dist_eq_norm, sub_zero, Prod.norm_def]
          exact max_lt (by linarith) (by linarith))
      refine ⟨r, hr, ?_, ?_⟩
      · intro n hn i j hij x hx y hy
        let n' : Fin (D + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
        have hs := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 (hA (x - center m D i, y - center m D j) hx hy).2 n') i) j
        change (x - center m D i, y - center m D j) ∈
          separationOffsets m D n' i j at hs
        simpa [separationOffsets, n', hij, ite_eq_left, mem_ofPred_eq, (show center m D i + (x - center m D i) = x by abel), (show center m D j + (y - center m D j) = y by abel)] using hs
      · intro n hn i x hx y hy hxy
        let n' : Fin (D + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
        have hi := mem_iInter.1 (hA (x - center m D i, y - center m D i) hx hy).1 n'
        change ‖(cover ^ n) ((x - center m D i) - (y - center m D i))‖ < 1 at hi
        rw [(show (x - center m D i) - (y - center m D i) = x - y by abel), map_sub] at hi
        exact (fun n ↦ show Function.Injective (cover ^ n : Plane →L[ℝ] Plane) by
            induction n with
            | zero => exact Function.injective_id
            | succ n ih =>
                intro x y h
                rw [pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp] at h
                exact ih ((show Function.Injective cover by
                    intro x y h
                    have h1 := congrArg Prod.fst h
                    have h2 := congrArg Prod.snd h
                    simp [cover_apply] at h1 h2
                    apply Prod.ext <;> linarith) h)) n (sub_eq_zero.1 (lattice_norm_lt_one hxy hi)))
  let r := R / (1 + ‖a‖ + ‖b‖)
  have hr : 0 < r := div_pos hR (by positivity)
  have hB (i : Fin m) : orientedRectangle (center m D i) a b (2 * r) ⊆
      rectangle (center m D i) (2 * R) := by
    simpa [r, mul_div_assoc] using
      (fun c r (hr : 0 ≤ r) ↦ show orientedRectangle c a b (r / (1 + ‖a‖ + ‖b‖)) ⊆ rectangle c r by
          intro x hx
          rcases hx with ⟨ξ, η, hξ, hη, rfl⟩
          change ‖c + ξ • a + η • b - c‖ ≤ r
          rw [(show c + ξ • a + η • b - c = ξ • a + η • b by abel)]
          have hE : 0 < 1 + ‖a‖ + ‖b‖ := by positivity
          have hI : 0 ≤ r / (1 + ‖a‖ + ‖b‖) := div_nonneg hr hE.le
          calc
            ‖ξ • a + η • b‖ ≤ ‖ξ • a‖ + ‖η • b‖ := norm_add_le _ _
            _ = |ξ| * ‖a‖ + |η| * ‖b‖ := by simp [norm_smul, Real.norm_eq_abs]
            _ ≤ (r / (1 + ‖a‖ + ‖b‖)) * (‖a‖ + ‖b‖) := by
              nlinarith [mul_le_mul_of_nonneg_right hξ (norm_nonneg a),
                mul_le_mul_of_nonneg_right hη (norm_nonneg b)]
            _ ≤ (r / (1 + ‖a‖ + ‖b‖)) * (1 + ‖a‖ + ‖b‖) := by linarith
            _ = r := div_mul_cancel₀ _ (ne_of_gt hE)) (center m D i) (2 * R) (by positivity)
  refine ⟨r, hr, ?_, ?_⟩
  · intro level n hn i j hij
    apply (fun (level n : ℕ) (S T : Set Plane)
      (hD : ∀ x ∈ S, ∀ y ∈ T, ¬ torusEq ((cover ^ n) x) y) ↦ show Disjoint (liftedSupport level S) (liftedSupport (level + n) T) by
        apply disjoint_left.2
        intro Y hS hT
        rcases hS with ⟨x, hx, hYx⟩
        rcases hT with ⟨y, hy, hYy⟩
        have hC := cover_pow_torusEq n hYx
        rw [(show (cover ^ n) ((cover ^ level) Y) = (cover ^ (level + n)) Y by rw [Nat.add_comm level n, pow_add, _root_.mul_apply_eq_comp])] at hC
        exact hD x hx y hy ((fun {x y z : Plane} (hxy : torusEq x y) (hyz : torusEq y z) ↦ show torusEq x z by
            rcases hxy with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            rcases hyz with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
            refine ⟨⟨a + c, ?_⟩, ⟨b + d, ?_⟩⟩ <;> push_cast
            · dsimp at ha hc ⊢
              linarith
            · dsimp at hb hd ⊢
              linarith) (torusEq_symm hC) hYy))
    intro x hx y hy
    exact hD n hn i j hij x (hB i hx) y (hB j hy)
  · intro n hn i x hx y hy hxy
    exact hG n hn i x (hB i hx) y (hB i hy) hxy

end NavierStokes.SlotGeometry
