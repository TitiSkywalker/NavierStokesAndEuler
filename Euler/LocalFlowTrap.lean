module

public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.NNReal.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-! Short-time confinement uses a velocity bound only inside the trapping ball. -/

noncomputable section

namespace EulerComparatorLocalFlow

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean-value bound up to both endpoints, with derivatives required only in the interior. -/
theorem norm_sub_le_mul_of_hasDerivAt_Ioo (X X' : ℝ → E) {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hX : ContinuousOn X (Icc 0 T))
    (hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt X (X' s) s)
    (hbound : ∀ s ∈ Ioo 0 T, ‖X' s‖ ≤ M) :
    ‖X T - X 0‖ ≤ M * T := by
  have hlip : LipschitzOnWith ⟨M, hM⟩ X (Ioo 0 T) :=
    (convex_Ioo (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s hs => (hderiv s hs).hasDerivWithinAt) (fun s hs => hbound s hs)
  have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hT.ne
  have hlipclosed : LipschitzOnWith ⟨M, hM⟩ X (Icc 0 T) := by
    rw [← hcl]
    exact LipschitzOnWith.closure (by simpa only [hcl] using hX) hlip
  have h := lipschitzOnWith_iff_dist_le_mul.mp hlipclosed
    T (right_mem_Icc.mpr hT.le) 0 (left_mem_Icc.mpr hT.le)
  change dist (X T) (X 0) ≤ M * dist T 0 at h
  simpa only [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hT] using h

/-- A trajectory cannot first leave the ball before the local speed budget is exhausted.
No bound on the velocity outside `‖x‖ ≤ B` is used. -/
theorem norm_lt_of_local_speed_bound (X : ℝ → E) (V : ℝ → E → E)
    {δ A B M : ℝ} (hM : 0 ≤ M) (hAB : A < B) (hsmall : δ * M < B - A)
    (hX : ContinuousOn X (Icc 0 δ))
    (hderiv : ∀ s ∈ Ioo 0 δ, HasDerivAt X (V s (X s)) s)
    (hinitial : ‖X 0‖ ≤ A)
    (hbound : ∀ s ∈ Icc 0 δ, ∀ x : E, ‖x‖ ≤ B → ‖V s x‖ ≤ M) :
    ∀ t ∈ Icc 0 δ, ‖X t‖ < B := by
  intro t ht
  by_contra hnot
  let S : Set ℝ := {s ∈ Icc 0 δ | B ≤ ‖X s‖}
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le continuousOn_const hX.norm) (fun _ h => h.1)
  have hSn : S.Nonempty := ⟨t, ht, le_of_not_gt hnot⟩
  obtain ⟨s, hs⟩ := hSc.exists_isLeast hSn
  have hsI : s ∈ Icc 0 δ := hs.1.1
  have hsbound : B ≤ ‖X s‖ := hs.1.2
  have hspos : 0 < s := by
    have hsne : s ≠ 0 := by
      intro h
      rw [h] at hsbound
      exact (not_le_of_gt hAB) (hsbound.trans hinitial)
    exact lt_of_le_of_ne hsI.1 hsne.symm
  have hinside : ∀ r ∈ Ioo 0 s, ‖X r‖ < B := by
    intro r hr
    by_contra hn
    have hrS : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hsI.2⟩, le_of_not_gt hn⟩
    exact (not_le_of_gt hr.2) (hs.2 hrS)
  have hdisplacement : ‖X s - X 0‖ ≤ M * s :=
    norm_sub_le_mul_of_hasDerivAt_Ioo X (fun r => V r (X r)) hspos hM
      (hX.mono (fun _ hr => ⟨hr.1, hr.2.trans hsI.2⟩))
      (fun r hr => hderiv r ⟨hr.1, hr.2.trans_le hsI.2⟩)
      (fun r hr => hbound r ⟨hr.1.le, hr.2.le.trans hsI.2⟩ (X r) (hinside r hr).le)
  have hnorm : ‖X s‖ ≤ M * s + A := by
    calc
      ‖X s‖ = ‖(X s - X 0) + X 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖X s - X 0‖ + ‖X 0‖ := norm_add_le _ _
      _ ≤ M * s + A := add_le_add hdisplacement hinitial
  have hbudget : M * s ≤ M * δ := mul_le_mul_of_nonneg_left hsI.2 hM
  linarith

end EulerComparatorLocalFlow
