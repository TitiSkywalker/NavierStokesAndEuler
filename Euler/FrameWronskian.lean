module

public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-! Conservation of the antisymmetric frame pairing for a particle flow
whose acceleration gradient is a symmetric operator. -/

noncomputable section


open Set InnerProductSpace
open scoped Topology

namespace Euler.ComparatorBridge
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem frame_wronskian_constant
    (F G H B : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0 < T)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (G t) (Icc 0 T) t)
    (hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (H t) (Icc 0 T) t)
    (hH : ∀ t ∈ Icc 0 T, ∀ v, H t v = -(B t (F t v)))
    (hB : ∀ t ∈ Icc 0 T, (B t).IsSymmetric)
    (v w : E) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⟪G t v, F t w⟫_ℝ - ⟪F t v, G t w⟫_ℝ =
      ⟪G 0 v, F 0 w⟫_ℝ - ⟪F 0 v, G 0 w⟫_ℝ := by
  let q : ℝ → ℝ := fun r => ⟪G r v, F r w⟫_ℝ - ⟪F r v, G r w⟫_ℝ
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasDerivWithinAt q 0 (Icc 0 T) r := by
    have hfv := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivWithinAt r (hF r hr)
    have hfw := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivWithinAt r (hF r hr)
    have hgv := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivWithinAt r (hG r hr)
    have hgw := (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp_hasDerivWithinAt r (hG r hr)
    have hh := (hgv.inner ℝ hfw).sub (hfv.inner ℝ hgw)
    convert! hh using 1
    change 0 = (⟪G r v, G r w⟫_ℝ + ⟪H r v, F r w⟫_ℝ) -
      (⟪F r v, H r w⟫_ℝ + ⟪G r v, G r w⟫_ℝ)
    have hb : ⟪B r (F r v), F r w⟫_ℝ = ⟪F r v, B r (F r w)⟫_ℝ := hB r hr _ _
    rw [hH r hr v, hH r hr w, inner_neg_left, inner_neg_right, hb]
    ring
  exact constant_of_derivWithin_zero
    (fun r hr => (hd r hr).differentiableWithinAt)
    (fun r hr => (hd r ⟨hr.1, hr.2.le⟩).derivWithin
      (uniqueDiffOn_Icc hT r ⟨hr.1, hr.2.le⟩)) t ht

/-- An initially symmetric Eulerian velocity gradient stays symmetric.
The two frame identities identify that gradient as `G * F⁻¹`. -/
theorem strain_symmetric_of_frame_wronskian
    (F G H B S J : ℝ → E →L[ℝ] E) (T : ℝ) (hT : 0 < T)
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (G t) (Icc 0 T) t)
    (hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (H t) (Icc 0 T) t)
    (hH : ∀ t ∈ Icc 0 T, ∀ v, H t v = -(B t (F t v)))
    (hB : ∀ t ∈ Icc 0 T, (B t).IsSymmetric)
    (hS : ∀ t ∈ Icc 0 T, ∀ v, G t v = S t (F t v))
    (hJ : ∀ t ∈ Icc 0 T, ∀ v, F t (J t v) = v)
    (hzero : (S 0).IsSymmetric)
    (t : ℝ) (ht : t ∈ Icc 0 T) : (S t).IsSymmetric := by
  intro v w
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hh := frame_wronskian_constant F G H B T hT hF hG hH hB (J t v) (J t w) t ht
  rw [hS t ht, hS t ht, hJ t ht, hJ t ht, hS 0 hz, hS 0 hz] at hh
  have hs : ⟪S 0 (F 0 (J t v)), F 0 (J t w)⟫_ℝ =
      ⟪F 0 (J t v), S 0 (F 0 (J t w))⟫_ℝ := hzero _ _
  rw [hs] at hh
  exact sub_eq_zero.mp (hh.trans (sub_self _))

end Euler.ComparatorBridge
