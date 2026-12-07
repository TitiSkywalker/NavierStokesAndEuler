module

public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SProd
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-!
# Vorticity support along ordinary particle trajectories

The ODE lemma only needs a bound on the coefficient along one compact
trajectory. It does not assume a spatially uniform bound on the velocity or
its derivatives. The transport theorem below uses an ordinary differential
equation for vorticity, not a prescribed support condition.
-/

noncomputable section

open Set InnerProductSpace
open scoped Topology

namespace Euler.ComparatorBridge
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniqueness of the zero solution of a continuous linear ODE, allowing only
interior derivatives and continuity at the two endpoints. -/
theorem linearODE_eq_zero (w : ℝ → E) (B : ℝ → E →L[ℝ] E) (T : ℝ)
    (hw : ContinuousOn w (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt w (B t (w t)) t)
    (hzero : w 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) : w t = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hB).isBounded.exists_norm_le
  let q : ℝ → ℝ := fun r => Real.exp (-(2 * K) * r) * ‖w r‖ ^ 2
  have hq : ContinuousOn q (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hw.norm.pow 2)
  have hqd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt q
        (Real.exp (-(2 * K) * r) *
          (2 * ⟪w r, B r (w r)⟫_ℝ - 2 * K * ‖w r‖ ^ 2)) r := by
    have h := (((hasDerivAt_id r).const_mul (-(2 * K))).exp).mul (hd r hr).norm_sq
    convert! h using 1
    simp only [id_eq]
    ring
  have hanti : AntitoneOn q (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hq
    · intro r hr
      exact (hqd r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Ioo 0 T := by simpa only [interior_Icc] using hr
      rw [(hqd r hr').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hnorm : ‖B r (w r)‖ ≤ K * ‖w r‖ :=
        ((B r).le_opNorm (w r)).trans
          (mul_le_mul_of_nonneg_right (hK _ (mem_image_of_mem B ⟨hr'.1.le, hr'.2.le⟩))
            (norm_nonneg _))
      have hi := (real_inner_le_norm (w r) (B r (w r))).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
      linarith
  have hqt : q t ≤ 0 := by
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    simpa only [q, hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      hanti hz ht ht.1
  have hsq : ‖w t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hqt (Real.exp_pos _)
  have hn : ‖w t‖ = 0 := by nlinarith [norm_nonneg (w t)]
  exact norm_eq_zero.mp hn


/-- A field satisfying the stretching equation along a genuine trajectory
stays zero on that trajectory if it is initially zero. Coefficient
boundedness follows from continuity on the compact time interval. -/
theorem transport_eq_zero_along_trajectory
    (ω u : ℝ × E → E) (X : ℝ → E) (T : ℝ)
    (hω : ContinuousOn ω (Icc 0 T ×ˢ (univ : Set E)))
    (hX : ContinuousOn X (Icc 0 T))
    (hB : ContinuousOn (fun r => fderiv ℝ (fun x => u (r, x)) (X r)) (Icc 0 T))
    (hωdiff : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ ω (r, X r))
    (hmaterial : ∀ r ∈ Ioo 0 T,
      fderiv ℝ ω (r, X r) (1, u (r, X r)) =
        fderiv ℝ (fun x => u (r, x)) (X r) (ω (r, X r)))
    (hXderiv : ∀ r ∈ Ioo 0 T, HasDerivAt X (u (r, X r)) r)
    (hzero : ω (0, X 0) = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ω (t, X t) = 0 := by
  apply linearODE_eq_zero (fun r => ω (r, X r))
    (fun r => fderiv ℝ (fun x => u (r, x)) (X r)) T
  · exact hω.comp (continuousOn_id.prodMk hX) (fun r hr => ⟨hr, mem_univ _⟩)
  · exact hB
  · intro r hr
    have h := (hωdiff r hr).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hXderiv r hr))
    simpa only [Function.comp_def, id_eq, hmaterial r hr] using h
  · exact hzero
  · exact ht

end Euler.ComparatorBridge
