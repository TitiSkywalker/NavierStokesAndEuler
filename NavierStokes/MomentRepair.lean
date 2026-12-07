module

public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.NNReal.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.CoeSort
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Subtype
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.ExistsUnique
public import Mathlib.Logic.Function.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Defs

@[expose] public section

/-!
# Finite moment repair

This file proves the finite-dimensional algebra behind the manuscript's moment
repairs. Nonsingularity is an explicit hypothesis for an arbitrary family of
moment functionals and correction profiles. It is proved separately for a
two-row weighted point-evaluation matrix. No assertion about the existence of
smooth bumps or the conditioning of their moment matrices is implicit here.
-/

noncomputable section

open scoped BigOperators NNReal

namespace NavierStokes.MomentRepair
open scoped BigOperators NNReal

section LinearRepair

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℝ V]

/-- Coefficients obtained using the actual matrix inverse. -/
def coefficients (B : Matrix ι ι ℝ) (d : ι → ℝ) : ι → ℝ := B⁻¹.mulVec d

theorem matrix_mul_coefficients (B : Matrix ι ι ℝ) (hB : B.det ≠ 0)
    (d : ι → ℝ) : B.mulVec (coefficients B d) = d := by
  rw [coefficients, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]

end LinearRepair

section Support

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

end Support

section NonlinearRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed-point iteration used to solve `B c + Q c = d`. -/
def correctionIteration (B : E ≃L[ℝ] E) (Q : E → E) (d c : E) : E :=
  B.symm (d - Q c)

/-- The quantitative hypotheses in Lemma 3.7 make the correction ball invariant. -/
theorem correctionIteration_norm_le
    (B : E ≃L[ℝ] E) (Q : E → E) (d : E) (β K r : ℝ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hB : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖)
    (hQ : ∀ x, ‖x‖ ≤ r → ‖Q x‖ ≤ K * ‖x‖ ^ 2)
    (hsmall : 4 * β * K * r ≤ 1) (hd : 2 * β * ‖d‖ ≤ r)
    (c : E) (hc : ‖c‖ ≤ r) : ‖correctionIteration B Q d c‖ ≤ r := by
  have hc2 : ‖c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg c]
  have hQc : ‖Q c‖ ≤ K * r ^ 2 :=
    (hQ c hc).trans (mul_le_mul_of_nonneg_left hc2 hK)
  have hsr := mul_le_mul_of_nonneg_right hsmall hr
  calc
    ‖correctionIteration B Q d c‖ ≤ β * ‖d - Q c‖ := hB _
    _ ≤ β * (‖d‖ + ‖Q c‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ
    _ ≤ β * (‖d‖ + K * r ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hQc _) hβ
    _ ≤ r := by linarith

/-- On the correction ball the iteration has Lipschitz constant at most `1/2`. -/
theorem correctionIteration_sub_le
    (B : E ≃L[ℝ] E) (Q : E → E) (d : E) (β K r : ℝ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hB : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖)
    (hQ : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖Q x - Q y‖ ≤ K * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * β * K * r ≤ 1)
    (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖correctionIteration B Q d x - correctionIteration B Q d y‖ ≤
      (1 / 2 : ℝ) * ‖x - y‖ := by
  have hsum : ‖x‖ + ‖y‖ ≤ 2 * r := by linarith
  have hcoef : β * (K * (2 * r)) ≤ (1 / 2 : ℝ) := by linarith [hsmall]
  calc
    ‖correctionIteration B Q d x - correctionIteration B Q d y‖ =
        ‖B.symm ((d - Q x) - (d - Q y))‖ := by rw [map_sub]; rfl
    _ ≤ β * ‖(d - Q x) - (d - Q y)‖ := hB _
    _ = β * ‖Q x - Q y‖ := by
      rw [sub_sub_sub_cancel_left, norm_sub_rev]
    _ ≤ β * (K * (‖x‖ + ‖y‖) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (hQ x hx y hy) hβ
    _ ≤ β * (K * (2 * r) * ‖x - y‖) := by
      apply mul_le_mul_of_nonneg_left _ hβ
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK)
        (norm_nonneg _)
    _ = (β * (K * (2 * r))) * ‖x - y‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)

/--
The existence and local uniqueness part of the manuscript's quadratic moment
adjustment, proved by Banach's fixed-point theorem. The hypotheses are explicit
inverse and quadratic remainder bounds. Smooth dependence on extra parameters
is not asserted.
-/
theorem exists_unique_small_correction [CompleteSpace E]
    (B : E ≃L[ℝ] E) (Q : E → E) (d : E) (β K r : ℝ)
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hB : ∀ x, ‖B.symm x‖ ≤ β * ‖x‖)
    (hQnorm : ∀ x, ‖x‖ ≤ r → ‖Q x‖ ≤ K * ‖x‖ ^ 2)
    (hQdiff : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖Q x - Q y‖ ≤ K * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * β * K * r ≤ 1) (hd : 2 * β * ‖d‖ ≤ r) :
    ∃! c : E, ‖c‖ ≤ r ∧ B c + Q c = d := by
  let f : E → E := correctionIteration B Q d
  let S : Set E := Metric.closedBall 0 r
  have hmaps : Set.MapsTo f S S := by
    intro c hc
    apply (Metric.mem_closedBall).mpr
    rw [dist_zero_right]
    exact correctionIteration_norm_le B Q d β K r hβ hK hr hB hQnorm hsmall hd c
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hc)
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f S S) := by
    refine ⟨(div_lt_one (by norm_num : (0 : ℝ≥0) < 2)).mpr (by norm_num),
      LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact correctionIteration_sub_le B Q d β K r hβ hK hB hQdiff hsmall x y
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [S, Metric.mem_closedBall, dist_zero_right] using y.property)
  have hcomplete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hzero : (0 : E) ∈ S := by simpa [S] using hr
  obtain ⟨c, hcS, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hmaps hcontract hzero (edist_ne_top 0 (f 0))
  have hc : ‖c‖ ≤ r := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hcS
  have heq : B c + Q c = d := by
    apply eq_sub_iff_add_eq.mp
    have h := congrArg B hfix
    simpa only [f, correctionIteration, ContinuousLinearEquiv.apply_symm_apply] using h.symm
  refine ⟨c, ⟨hc, heq⟩, ?_⟩
  intro y hy
  have hyfix : correctionIteration B Q d y = y := by
    apply B.injective
    change B (B.symm (d - Q y)) = B y
    rw [B.apply_symm_apply]
    exact (eq_sub_iff_add_eq.mpr hy.2).symm
  have hdist := correctionIteration_sub_le B Q d β K r hβ hK hB hQdiff hsmall y c hy.1 hc
  change correctionIteration B Q d c = c at hfix
  rw [hyfix, hfix] at hdist
  have hnorm : ‖y - c‖ = 0 := by linarith [norm_nonneg (y - c)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end NonlinearRepair

end NavierStokes.MomentRepair
