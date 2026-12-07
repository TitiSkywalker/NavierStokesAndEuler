module

public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.RelClasses
public import Mathlib.Order.TypeTags
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-!
# Smooth gluing from matching one-sided derivative jets

If a real-parameter curve is smooth on each closed half-line and all of its
one-sided derivatives agree at the common endpoint, its piecewise glue is
smooth. The derivatives are actual `iteratedDerivWithin` values. No smooth
extension across the endpoint is assumed for either branch.

This is the gluing step needed after the left endpoint regularity and the
right Taylor--Borel construction in Lemmas 11.5--11.6. It does not construct a
right branch with arbitrary prescribed jets.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.EndpointExtension
open scoped ContDiff

/-- Take the left branch through the joining point, and the right branch after it. -/
def glue {V : Type*} (a : ℝ) (left right : ℝ → V) (x : ℝ) : V :=
  if x ≤ a then left x else right x

theorem glue_eq_left {V : Type*} {a x : ℝ} {left right : ℝ → V} (hx : x ≤ a) :
    glue a left right x = left x := by
  simp only [glue, ite_eq_left hx]

/-- Matching endpoint values let the glued function agree with the right
branch on its entire closed half-line, including the joining point. -/
theorem glue_eqOn_right {V : Type*} {a : ℝ} {left right : ℝ → V}
    (hvalue : left a = right a) : EqOn (glue a left right) right (Ici a) := by
  intro x hx
  by_cases hxa : x ≤ a
  · have hEq : x = a := le_antisymm hxa hx
    subst x
    simpa only [glue, ite_eq_left le_rfl] using hvalue
  · simp only [glue, ite_eq_right hxa]

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First-order gluing: compatible one-sided derivatives combine into an
ordinary derivative at the join, as well as away from it. -/
theorem hasDerivAt_glue {a : ℝ} {left right leftDeriv rightDeriv : ℝ → V}
    (hleft : ∀ x ≤ a, HasDerivWithinAt left (leftDeriv x) (Iic a) x)
    (hright : ∀ x, a ≤ x → HasDerivWithinAt right (rightDeriv x) (Ici a) x)
    (hvalue : left a = right a) (hderiv : leftDeriv a = rightDeriv a) (x : ℝ) :
    HasDerivAt (glue a left right) (glue a leftDeriv rightDeriv x) x := by
  have hL (y : ℝ) (hy : y ≤ a) :
      HasDerivWithinAt (glue a left right) (leftDeriv y) (Iic a) y :=
    (hleft y hy).congr_of_mem (fun z hz => glue_eq_left hz) hy
  have hR (y : ℝ) (hy : a ≤ y) :
      HasDerivWithinAt (glue a left right) (rightDeriv y) (Ici a) y :=
    (hright y hy).congr_of_mem (glue_eqOn_right hvalue) hy
  rcases lt_trichotomy x a with hlt | heq | hgt
  · simpa only [glue, ite_eq_left hlt.le] using (hL x hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · subst x
    have hright' : HasDerivWithinAt (glue a left right) (leftDeriv a) (Ici a) a := by
      rw [hderiv]
      exact hR a le_rfl
    have h := (hL a le_rfl).union hright'
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, glue, ite_eq_left le_rfl] using h
  · simpa only [glue, ite_eq_right (not_le_of_gt hgt)] using
      (hR x hgt.le).hasDerivAt (Ici_mem_nhds hgt)

/-- Glue the genuine `n`-th derivatives on the two closed half-lines. -/
def gluedJet (a : ℝ) (left right : ℝ → V) (n : ℕ) : ℝ → V :=
  glue a (iteratedDerivWithin n left (Iic a)) (iteratedDerivWithin n right (Ici a))

/-- Smoothness on each side supplies the next derivative; matching endpoint
jets makes every glued jet ordinarily differentiable across the endpoint. -/
theorem hasDerivAt_gluedJet {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (gluedJet a left right n) (gluedJet a left right (n + 1) x) x := by
  apply hasDerivAt_glue
  · intro y hy
    have hd := (hleft.differentiableOn_iteratedDerivWithin (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
      (uniqueDiffOn_Iic a) y hy).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ] using hd
  · intro y hy
    have hd := (hright.differentiableOn_iteratedDerivWithin (m := n)
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)
      (uniqueDiffOn_Ici a) y hy).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ] using hd
  · exact hmatch n
  · exact hmatch (n + 1)

/-- Every ordinary derivative of the glued function is exactly the appropriate
piecewise one-sided derivative, including at the joining point. -/
theorem iteratedDeriv_glue {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a)
    (n : ℕ) :
    iteratedDeriv n (glue a left right) = gluedJet a left right n := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, gluedJet, iteratedDerivWithin_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_gluedJet hleft hright hmatch n x).deriv

/-- Main smooth gluing theorem. The inputs require smoothness only on each
closed half-line and matching actual one-sided jets. -/
theorem contDiff_glue {a : ℝ} {left right : ℝ → V}
    (hleft : ContDiffOn ℝ ∞ left (Iic a))
    (hright : ContDiffOn ℝ ∞ right (Ici a))
    (hmatch : ∀ n : ℕ,
      iteratedDerivWithin n left (Iic a) a = iteratedDerivWithin n right (Ici a) a) :
    ContDiff ℝ ∞ (glue a left right) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_glue hleft hright hmatch n]
  intro x
  exact (hasDerivAt_gluedJet hleft hright hmatch n x).differentiableAt

end Normed

end NavierStokes.EndpointExtension
