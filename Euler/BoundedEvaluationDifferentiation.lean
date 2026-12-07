module

public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.IsApply
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Order.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-! Joint differentiation through uniformly bounded evaluation operators.
Strong continuity on the derivative vector suffices; operator-norm continuity
or differentiability of the whole family of evaluation maps is unnecessary. -/

noncomputable section

namespace EulerBoundedEvaluation

open Filter Asymptotics ContinuousLinearMap
open scoped Topology

variable {X H V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasFDerivAt (E : X → H →L[ℝ] V) (C : ℝ) (hE : ∀ x, ‖E x‖ ≤ C)
    (u : ℝ → H) (u' : H) (t : ℝ) (x : X)
    (hu : HasDerivAt u u' t) (D : X →L[ℝ] V)
    (hx : HasFDerivAt (fun y => E y (u t)) D x)
    (hc : ContinuousAt (fun y => E y u') x) :
    HasFDerivAt (fun q : ℝ × X => E q.2 (u q.1))
      (((toSpanSingleton ℝ (E x u')).comp (fst ℝ ℝ X)) + D.comp (snd ℝ ℝ X)) (t,x) := by
  let l : Filter (ℝ × X) := 𝓝 (t,x)
  have htend : Tendsto (Prod.fst : ℝ × X → ℝ) l (𝓝 t) := continuous_fst.tendsto (t,x)
  have hxend : Tendsto (Prod.snd : ℝ × X → X) l (𝓝 x) := continuous_snd.tendsto (t,x)
  have hfst : (fun q : ℝ × X => q.1-t) =O[l] fun q => q-(t,x) := by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun q => by
      change ‖(q-(t,x)).1‖ ≤ 1*‖q-(t,x)‖
      rw [one_mul]
      exact norm_fst_le (q-(t,x)))
  have hsnd : (fun q : ℝ × X => q.2-x) =O[l] fun q => q-(t,x) := by
    apply IsBigO.of_bound 1
    exact Filter.Eventually.of_forall (fun q => by
      change ‖(q-(t,x)).2‖ ≤ 1*‖q-(t,x)‖
      rw [one_mul]
      exact norm_snd_le (q-(t,x)))
  have hr : (fun q : ℝ × X => u q.1-u t-(q.1-t) • u') =o[l] fun q => q-(t,x) :=
    (hu.isLittleO.comp_tendsto htend).trans_isBigO hfst
  have hbound : (fun q : ℝ × X => E q.2 (u q.1-u t-(q.1-t) • u')) =O[l]
      fun q => u q.1-u t-(q.1-t) • u' := by
    apply IsBigO.of_bound C
    exact Filter.Eventually.of_forall (fun q =>
      ((E q.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hE q.2) (norm_nonneg _)))
  have hfirst := hbound.trans_isLittleO hr
  have hcont : Tendsto (fun q : ℝ × X => E q.2 u'-E x u') l (𝓝 0) := by
    simpa only [sub_self,Function.comp_def] using
      (hc.tendsto.comp hxend).sub_const (E x u')
  have hsmall : (fun q : ℝ × X => E q.2 u'-E x u') =o[l] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr hcont
  have hsecond : (fun q : ℝ × X => (q.1-t) • (E q.2 u'-E x u')) =o[l]
      fun q => q-(t,x) := by
    have h := (isBigO_refl (fun q : ℝ × X => q.1-t) l).smul_isLittleO hsmall
    simp only [smul_eq_mul,mul_one] at h
    exact h.trans_isBigO hfst
  have hthird : (fun q : ℝ × X => E q.2 (u t)-E x (u t)-D (q.2-x)) =o[l]
      fun q => q-(t,x) :=
    (hx.isLittleO.comp_tendsto hxend).trans_isBigO hsnd
  apply hasFDerivAt_iff_isLittleO.mpr
  apply ((hfirst.add hsecond).add hthird).congr_left
  intro q
  simp only [map_sub,map_smul,add_apply,comp_apply,toSpanSingleton_apply,coe_fst',coe_snd']
  module

end EulerBoundedEvaluation
