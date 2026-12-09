module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Logic.IsEmpty.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Order.Lattice
public import Mathlib.Order.Notation
public import Mathlib.Order.RelClasses
public import Mathlib.Order.TypeTags
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.UniformSpace.Defs
open Real

@[expose] public section

/-!
# A concrete smooth exponential-flat edge

For `c > 0`, this file constructs the actual function `exp (-c / x^2)` on
`x > 0`, extended by zero on `x ≤ 0`. The proof works with polynomial multiples
in `x⁻¹`, an explicit family closed under differentiation. It establishes
smoothness, vanishing derivatives, and smooth inverse-power quotients.

These facts concern this scalar edge function, not the manuscript's stress
factorization, PDE estimates, or asserted smooth force extension.
-/

noncomputable section

open Filter Topology Polynomial

namespace NavierStokes.FlatCutoff

/-- The one-sided Gaussian-flat edge used as a scalar model in Section 4.6. -/
def edge (c x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else exp (-c / x ^ 2)

theorem edge_of_nonpos c {x} (hx : x ≤ 0) : edge c x = 0 := by
  simp [edge, hx]

@[simp] theorem edge_zero c : edge c 0 = 0 := edge_of_nonpos c le_rfl

theorem edge_of_pos c {x} (hx : 0 < x) :
    edge c x = exp (-c / x ^ 2) := by
  simp [edge, not_le_of_gt hx]

theorem edge_nonneg c x : 0 ≤ edge c x := by
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · rw [edge, ite_eq_right hx]
    exact (exp_pos _).le

theorem edge_pos c {x} (hx : 0 < x) : 0 < edge c x := by
  rw [edge_of_pos c hx]
  exact exp_pos _

/-- A family containing the edge and every inverse-power weighted edge. -/
def polynomialEdge (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x⁻¹ * edge c x

attribute [local simp] polynomialEdge

@[simp] theorem polynomialEdge_zero c p :
    polynomialEdge c p 0 = 0 := by simp

/-- Every polynomial in the inverse coordinate is defeated by this actual
edge exponential. The limit is two-sided and includes the zero extension. -/
theorem polynomialEdge_tendsto_zero {c} (hc : 0 < c) p :
    Tendsto (polynomialEdge c p) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun x => ‖p.eval x⁻¹ * expNegInvGlue x‖)
  · filter_upwards [gt_mem_nhds hc] with x hxc
    simp only [polynomialEdge, norm_mul, norm_eq_abs,
      abs_of_nonneg (edge_nonneg c x), abs_of_nonneg (expNegInvGlue.nonneg x)]
    exact mul_le_mul_of_nonneg_left ((fun {c x : ℝ} (hxc : x ≤ c) ↦ show edge c x ≤ expNegInvGlue x by
        by_cases hx : x ≤ 0
        · rw [edge_of_nonpos c hx, expNegInvGlue.zero_of_nonpos hx]
        · have hx' : 0 < x := lt_of_not_ge hx
          rw [edge_of_pos c hx']
          simp only [expNegInvGlue, ite_eq_right hx]
          apply exp_le_exp.2
          simpa only [neg_div] using neg_le_neg (show x⁻¹ ≤ c / x ^ 2 by
              apply (le_div_iff₀ (sq_pos_of_pos hx')).2
              calc
                x⁻¹ * x ^ 2 = x := by field_simp
                _ ≤ c := hxc)) hxc.le) (abs_nonneg _)
  · simpa only [norm_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm

/-- The polynomial transformation induced by differentiating an inverse
polynomial times the edge: `2 c X³ p - X² p'`. -/
def derivativePolynomial (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (2 * c) * X ^ 3 * p - X ^ 2 * p.derivative

attribute [local simp] div_eq_mul_inv

theorem polynomialEdge_hasDerivAt {c} (hc : 0 < c) p x :
    HasDerivAt (polynomialEdge c p)
      (polynomialEdge c (derivativePolynomial c p) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [polynomialEdge, edge_of_nonpos c hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [edge_of_nonpos c hy.le]
  · rw [polynomialEdge_zero, hasDerivAt_iff_tendsto_slope]
    refine ((polynomialEdge_tendsto_zero hc (p * X)).mono_left inf_le_left).congr ?_
    intro x
    simp [slope_def_field, mul_right_comm]
  · have hA : HasDerivAt (fun y => y⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv hx.ne'
    convert! (((p.hasDerivAt x⁻¹).comp x hA).mul ((((hA.pow 2).const_mul (-c)).exp))).congr_of_eventuallyEq ?_ using 1
    · simp [derivativePolynomial, edge_of_pos c hx]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [edge_of_pos c hy, inv_pow]

theorem polynomialEdge_differentiable {c} (hc : 0 < c) p :
    Differentiable ℝ (polynomialEdge c p) :=
  fun x => (polynomialEdge_hasDerivAt hc p x).differentiableAt

/-- The full inverse-polynomial family is smooth, including at the edge. -/
theorem polynomialEdge_contDiff {c} (hc : 0 < c) p {n : ℕ∞} :
    ContDiff ℝ n (polynomialEdge c p) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing p with
  | zero => exact contDiff_zero.2 (polynomialEdge_differentiable hc p).continuous
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨polynomialEdge_differentiable hc p, by simp, ?_⟩
    convert! ih (derivativePolynomial c p) using 2
    funext x
    exact (polynomialEdge_hasDerivAt hc p x).deriv

/-- The concrete one-sided exponential edge is `C^∞`. -/
theorem edge_contDiff {c} (hc : 0 < c) {n : ℕ∞} : ContDiff ℝ n (edge c) := by
  convert! polynomialEdge_contDiff hc (1 : ℝ[X]) (n := n) using 1
  funext x
  simp

/-- The explicit derivative polynomial after `m` differentiations. -/
def jetPolynomial (c : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => derivativePolynomial c (jetPolynomial c p m)

theorem iteratedDeriv_polynomialEdge {c} (hc : 0 < c) p m :
    iteratedDeriv m (polynomialEdge c p) = polynomialEdge c (jetPolynomial c p m) := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (polynomialEdge_hasDerivAt hc (jetPolynomial c p m) x).deriv

@[simp] theorem polynomialEdge_one c : polynomialEdge c 1 = edge c := by
  funext x
  simp

/-- Division by an arbitrary natural power stays inside the smooth family. -/
theorem polynomialEdge_div_pow c p loss :
    (fun x => polynomialEdge c p x / x ^ loss) = polynomialEdge c (p * X ^ loss) := by
  funext x
  simp [inv_pow, mul_assoc, mul_comm]

/-- The total quotient, with value zero at the origin, is genuinely smooth. -/
theorem edge_div_pow_contDiff {c} (hc : 0 < c) loss {n : ℕ∞} :
    ContDiff ℝ n (fun x => edge c x / x ^ loss) := by
  rw [← polynomialEdge_one c, polynomialEdge_div_pow]
  exact polynomialEdge_contDiff hc _

/-- Every derivative decays faster than every inverse power can grow. This
is a limit for the constructed function, with no assumed flatness predicate. -/
theorem weighted_iteratedDeriv_tendsto_zero {c} (hc : 0 < c) m loss :
    Tendsto (fun x => iteratedDeriv m (edge c) x / x ^ loss) (𝓝 0) (𝓝 0) := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m,
    polynomialEdge_div_pow]
  exact polynomialEdge_tendsto_zero hc _

/-- Exponential flat factors can also be divided when a positive exponential
margin remains. This identity includes the common zero region. -/
theorem edge_div_edge c d :
    (fun x => edge c x / edge d x) = edge (c - d) := by
  funext x
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · simp only [edge, ite_eq_right hx, ← exp_sub]
    congr 1
    ring

end NavierStokes.FlatCutoff
