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
  if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)

theorem edge_of_nonpos (c : ℝ) {x : ℝ} (hx : x ≤ 0) : edge c x = 0 := by
  simp [edge, hx]

@[simp] theorem edge_zero (c : ℝ) : edge c 0 = 0 := edge_of_nonpos c le_rfl

theorem edge_of_pos (c : ℝ) {x : ℝ} (hx : 0 < x) :
    edge c x = Real.exp (-c / x ^ 2) := by
  simp [edge, not_le_of_gt hx]

theorem edge_nonneg (c x : ℝ) : 0 ≤ edge c x := by
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · rw [edge, ite_eq_right hx]
    exact (Real.exp_pos _).le

theorem edge_pos (c : ℝ) {x : ℝ} (hx : 0 < x) : 0 < edge c x := by
  rw [edge_of_pos c hx]
  exact Real.exp_pos _

/-- Near zero, the square-inverse exponential is bounded by Mathlib's
already-constructed smooth inverse exponential. -/
theorem edge_le_glue {c x : ℝ} (hxc : x ≤ c) :
    edge c x ≤ expNegInvGlue x := by
  by_cases hx : x ≤ 0
  · rw [edge_of_nonpos c hx, expNegInvGlue.zero_of_nonpos hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    rw [edge_of_pos c hx']
    simp only [expNegInvGlue, ite_eq_right hx]
    apply Real.exp_le_exp.mpr
    have hi : x⁻¹ ≤ c / x ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hx')).2
      calc
        x⁻¹ * x ^ 2 = x := by field_simp
        _ ≤ c := hxc
    simpa only [neg_div] using neg_le_neg hi

/-- A family containing the edge and every inverse-power weighted edge. -/
def polynomialEdge (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x⁻¹ * edge c x

@[simp] theorem polynomialEdge_zero (c : ℝ) (p : ℝ[X]) :
    polynomialEdge c p 0 = 0 := by simp [polynomialEdge]

/-- Every polynomial in the inverse coordinate is defeated by this actual
edge exponential. The limit is two-sided and includes the zero extension. -/
theorem polynomialEdge_tendsto_zero {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Tendsto (polynomialEdge c p) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun x : ℝ => ‖p.eval x⁻¹ * expNegInvGlue x‖)
  · filter_upwards [gt_mem_nhds hc] with x hxc
    simp only [polynomialEdge, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (edge_nonneg c x), abs_of_nonneg (expNegInvGlue.nonneg x)]
    exact mul_le_mul_of_nonneg_left (edge_le_glue hxc.le) (abs_nonneg _)
  · simpa only [norm_zero] using (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).norm

/-- The polynomial transformation induced by differentiating an inverse
polynomial times the edge: `2 c X³ p - X² p'`. -/
def derivativePolynomial (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C (2 * c) * X ^ 3 * p - X ^ 2 * p.derivative

theorem polynomialEdge_hasDerivAt {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (polynomialEdge c p)
      (polynomialEdge c (derivativePolynomial c p) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [polynomialEdge, edge_of_nonpos c hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [polynomialEdge, edge_of_nonpos c hy.le]
  · rw [polynomialEdge_zero, hasDerivAt_iff_tendsto_slope]
    refine ((polynomialEdge_tendsto_zero hc (p * X)).mono_left inf_le_left).congr ?_
    intro x
    simp [slope_def_field, polynomialEdge, div_eq_mul_inv, mul_right_comm]
  · have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv hx.ne'
    have hpoly := (p.hasDerivAt x⁻¹).comp x hinv
    have hexp := (((hinv.pow 2).const_mul (-c)).exp)
    have hprod := hpoly.mul hexp
    convert! hprod.congr_of_eventuallyEq ?_ using 1
    · simp [polynomialEdge, derivativePolynomial, edge_of_pos c hx, div_eq_mul_inv]
      ring
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [polynomialEdge, edge_of_pos c hy, div_eq_mul_inv, inv_pow]

theorem polynomialEdge_differentiable {c : ℝ} (hc : 0 < c) (p : ℝ[X]) :
    Differentiable ℝ (polynomialEdge c p) :=
  fun x => (polynomialEdge_hasDerivAt hc p x).differentiableAt

/-- The full inverse-polynomial family is smooth, including at the edge. -/
theorem polynomialEdge_contDiff {c : ℝ} (hc : 0 < c) (p : ℝ[X]) {n : ℕ∞} :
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
theorem edge_contDiff {c : ℝ} (hc : 0 < c) {n : ℕ∞} : ContDiff ℝ n (edge c) := by
  convert! polynomialEdge_contDiff hc (1 : ℝ[X]) (n := n) using 1
  funext x
  simp [polynomialEdge]

/-- The explicit derivative polynomial after `m` differentiations. -/
def jetPolynomial (c : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | m + 1 => derivativePolynomial c (jetPolynomial c p m)

theorem iteratedDeriv_polynomialEdge {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (polynomialEdge c p) = polynomialEdge c (jetPolynomial c p m) := by
  induction m with
  | zero => simp [jetPolynomial]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (polynomialEdge_hasDerivAt hc (jetPolynomial c p m) x).deriv

@[simp] theorem polynomialEdge_one (c : ℝ) : polynomialEdge c 1 = edge c := by
  funext x
  simp [polynomialEdge]

/-- Division by an arbitrary natural power stays inside the smooth family. -/
theorem polynomialEdge_div_pow (c : ℝ) (p : ℝ[X]) (loss : ℕ) :
    (fun x => polynomialEdge c p x / x ^ loss) = polynomialEdge c (p * X ^ loss) := by
  funext x
  simp [polynomialEdge, div_eq_mul_inv, inv_pow, mul_assoc, mul_comm]

/-- The total quotient, with value zero at the origin, is genuinely smooth. -/
theorem edge_div_pow_contDiff {c : ℝ} (hc : 0 < c) (loss : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (fun x => edge c x / x ^ loss) := by
  rw [← polynomialEdge_one c, polynomialEdge_div_pow]
  exact polynomialEdge_contDiff hc _

/-- Every derivative decays faster than every inverse power can grow. This
is a limit for the constructed function, with no assumed flatness predicate. -/
theorem weighted_iteratedDeriv_tendsto_zero {c : ℝ} (hc : 0 < c) (m loss : ℕ) :
    Tendsto (fun x => iteratedDeriv m (edge c) x / x ^ loss) (𝓝 0) (𝓝 0) := by
  rw [← polynomialEdge_one c, iteratedDeriv_polynomialEdge hc 1 m,
    polynomialEdge_div_pow]
  exact polynomialEdge_tendsto_zero hc _

/-- Exponential flat factors can also be divided when a positive exponential
margin remains. This identity includes the common zero region. -/
theorem edge_div_edge (c d : ℝ) :
    (fun x => edge c x / edge d x) = edge (c - d) := by
  funext x
  by_cases hx : x ≤ 0
  · simp [edge, hx]
  · simp only [edge, ite_eq_right hx, ← Real.exp_sub]
    congr 1
    ring

end NavierStokes.FlatCutoff
