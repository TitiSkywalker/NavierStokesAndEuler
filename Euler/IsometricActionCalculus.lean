module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
open ContinuousLinearMap

@[expose] public section

/-! Closed differentiability for strongly continuous linear isometric actions. -/

noncomputable section

namespace EulerIsometricAction

open Filter
open scoped Topology

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_all (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u)
    u (D : P →L[ℝ] E) (h : HasFDerivAt (τ · u) D 0) a :
    HasFDerivAt (τ · u) ((τ a).toContinuousLinearMap.comp D) a := by
  simpa [Function.comp_def, id_eq, (show (fun b => τ a (τ (b-a) u)) = fun b => τ b u by
      funext b
      rw [hadd]
      congr 1
      abel_nf), comp_id] using (HasFDerivAt.comp (f := fun b => b-a) a (show HasFDerivAt (fun b => τ a (τ b u))
          ((τ a).toContinuousLinearMap.comp D) (a-a) by simpa [sub_self, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using ((τ a).toContinuousLinearMap.hasFDerivAt.comp (0 : P) h)) (show HasFDerivAt (fun b => b-a) (ContinuousLinearMap.id ℝ P) a by simpa [id_eq] using (hasFDerivAt_id a).sub_const a))

/-- Derivatives of an isometric orbit form a closed operator. -/
theorem hasFDerivAt_limit (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u) (hzero : ∀ u, τ 0 u = u)
    u (D : ℕ → P →L[ℝ] E) u₀ D₀
    (h : ∀ n, HasFDerivAt (τ · (u n)) (D n) 0)
    (hu : Tendsto u atTop (𝓝 u₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    HasFDerivAt (τ · u₀) D₀ 0 := by
  have hh := hasFDerivAt_of_tendstoUniformly ((fun τ {ι : Type} {l : Filter ι}
      D D₀ (hD : Tendsto D l (𝓝 D₀)) ↦ show TendstoUniformly (fun n a => (τ a).toContinuousLinearMap.comp (D n))
        (fun a => (τ a).toContinuousLinearMap.comp D₀) l by
      apply Metric.tendstoUniformly_iff.2
      intro ε hε
      filter_upwards [hD.eventually (Metric.ball_mem_nhds D₀ hε)] with n hn a
      exact (show dist ((τ a).toContinuousLinearMap.comp D₀)
          ((τ a).toContinuousLinearMap.comp (D n)) ≤ dist D₀ (D n) by
          rw [dist_eq_norm, dist_eq_norm, ← comp_sub]
          apply opNorm_le_bound _ (norm_nonneg _)
          intro v
          simpa only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometry.norm_map] using (D₀-D n).le_opNorm v).trans_lt (by simpa only [dist_comm] using hn)) τ D D₀ hD)
    (fun n a => hasFDerivAt_all τ hadd (u n) (D n) (h n) a)
    (fun a => (τ a).continuous.continuousAt.tendsto.comp hu) (0 : P)
  rwa [(show (τ 0).toContinuousLinearMap.comp D₀ = D₀ by
      ext a
      exact hzero (D₀ a))] at hh

end EulerIsometricAction
