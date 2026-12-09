module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Simps
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.MetricSpace.Algebra
open Real

@[expose] public section

/-!
# Reference pulse growth

This file verifies the scalar reference growth calculation in Lemma 8.5 and
Proposition A.4 of the supplied manuscript. The denominator `(1 + u^2)^(3/2)`
is written as `(1 + u^2) * sqrt (1 + u^2)` to avoid fractional-power notation.
These results do not assert bounds on the actual variable-coefficient ODE or
on its parameter derivatives.
-/

namespace NavierStokes.PulseGrowth

/-- Scalar growth of the positive reference mode after the chosen viscous damping. -/
noncomputable def netGrowth (lam u s : ℝ) : ℝ :=
  lam / sqrt (1 + s ^ 2) -
    lam * (1 + s ^ 2) / ((1 + u ^ 2) * sqrt (1 + u ^ 2))

theorem one_add_sq_pos (s : ℝ) : 0 < 1 + s ^ 2 := by
  positivity

theorem radius_pos s : 0 < sqrt (1 + s ^ 2) :=
  sqrt_pos.2 (one_add_sq_pos s)

theorem dampingDenominator_pos u :
    0 < (1 + u ^ 2) * sqrt (1 + u ^ 2) :=
  mul_pos (one_add_sq_pos u) (radius_pos u)

/-- Magnitude of either signed schedule, in the slot-time variable. -/
noncomputable def slotMagnitude (u ell v : ℝ) : ℝ := u / 2 + u * v / ell

theorem slotMagnitude_nonneg {u ell v} (hu : 0 ≤ u) (hell : 0 < ell)
    (hv : 0 ≤ v) : 0 ≤ slotMagnitude u ell v := by
  unfold slotMagnitude
  positivity

/-- Zero reference growth at the slot midpoint. -/
theorem netGrowth_slot_midpoint lam u ell (hell : ell ≠ 0) :
    netGrowth lam u (slotMagnitude u ell (ell / 2)) = 0 := by
  rw [(show slotMagnitude u ell (ell / 2) = u by
      unfold slotMagnitude
      field_simp; ring), (fun (lam u : ℝ) ↦ show netGrowth lam u u = 0 by
      unfold netGrowth
      field_simp [ne_of_gt (one_add_sq_pos u), ne_of_gt (radius_pos u)]; ring)]

end NavierStokes.PulseGrowth

end

-- merged from NavierStokes/GaussianEnvelope.lean
section
@[expose] public section

/-!
# Gaussian bounds from a decreasing instantaneous rate

The integral is oriented: a point before the midpoint reverses the integration
limits.  The main theorem proves the same quadratic bounds on both sides,
under local differentiability and derivative bounds on a convex domain.
-/

namespace NavierStokes.GaussianEnvelope

open Set MeasureTheory

/-- Envelope normalized to one at the midpoint. -/
noncomputable def envelope (rate : ℝ → ℝ) (midpoint time : ℝ) : ℝ :=
  exp (∫ x in midpoint..time, rate x)

/-- Exact integral of a centered affine rate, for either order of the endpoints. -/
theorem integral_centered_linear k midpoint a b :
    (∫ x in a..b, k * (x - midpoint)) =
      k * ((b - midpoint) ^ 2 - (a - midpoint) ^ 2) / 2 := by
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (f := fun x => x)
    (g := fun _ => midpoint)
    (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b)]
  rw [integral_id, intervalIntegral.integral_const]
  simp [smul_eq_mul]
  ring

/-- Local derivative bounds integrate to a quadratic sandwich around a zero of the rate.

No ordering of `midpoint` and `time` is assumed.  In the backwards case, both the
pointwise comparison and the oriented integral reverse order.
-/
theorem integral_quadratic_bounds {D} {rate}
    {midpoint time lower upper} (hD : Convex ℝ D)
    (hcont : ContinuousOn rate D)
    (hdiff : DifferentiableOn ℝ rate (interior D))
    (hderiv : ∀ x ∈ interior D, lower ≤ deriv rate x ∧ deriv rate x ≤ upper)
    (hm : midpoint ∈ D) (ht : time ∈ D) (hzero : rate midpoint = 0) :
    lower * (time - midpoint) ^ 2 / 2 ≤ (∫ x in midpoint..time, rate x) ∧
      (∫ x in midpoint..time, rate x) ≤ upper * (time - midpoint) ^ 2 / 2 := by
  have hlo := hD.mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun x hx => (hderiv x hx).1)
  have hhi := hD.image_sub_le_mul_sub_of_deriv_le hcont hdiff
    (fun x hx => (hderiv x hx).2)
  have hC (k : ℝ) : Continuous (fun x => k * (x - midpoint)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  rcases le_total midpoint time with hmt | htm
  · have hA : Icc midpoint time ⊆ D := hD.ordConnected.out hm ht
    have hB : IntervalIntegrable rate volume midpoint time :=
      (hcont.mono hA).intervalIntegrable_of_Icc hmt
    have hl : (∫ x in midpoint..time, lower * (x - midpoint)) ≤
        ∫ x in midpoint..time, rate x := by
      apply intervalIntegral.integral_mono_on hmt
        ((hC lower).intervalIntegrable midpoint time) hB
      intro x hx
      simpa [hzero, sub_zero] using hlo midpoint hm x (hA hx) hx.1
    have hu : (∫ x in midpoint..time, rate x) ≤
        ∫ x in midpoint..time, upper * (x - midpoint) := by
      apply intervalIntegral.integral_mono_on hmt hB
        ((hC upper).intervalIntegrable midpoint time)
      intro x hx
      simpa [hzero, sub_zero] using hhi midpoint hm x (hA hx) hx.1
    rw [integral_centered_linear] at hl hu
    simpa [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] using And.intro hl hu
  · have hA : Icc time midpoint ⊆ D := hD.ordConnected.out ht hm
    have hB : IntervalIntegrable rate volume time midpoint :=
      (hcont.mono hA).intervalIntegrable_of_Icc htm
    have hl : (∫ x in time..midpoint, upper * (x - midpoint)) ≤
        ∫ x in time..midpoint, rate x := by
      apply intervalIntegral.integral_mono_on htm
        ((hC upper).intervalIntegrable time midpoint) hB
      intro x hx
      have h := hhi x (hA hx) midpoint hm hx.2
      rw [hzero] at h
      linarith
    have hu : (∫ x in time..midpoint, rate x) ≤
        ∫ x in time..midpoint, lower * (x - midpoint) := by
      apply intervalIntegral.integral_mono_on htm hB
        ((hC lower).intervalIntegrable time midpoint)
      intro x hx
      have h := hlo x (hA hx) midpoint hm hx.2
      rw [hzero] at h
      linarith
    rw [integral_centered_linear] at hl hu
    rw [intervalIntegral.integral_symm time midpoint]
    constructor <;> linarith

@[simp] theorem envelope_at_midpoint rate midpoint :
    envelope rate midpoint midpoint = 1 := by
  simp [envelope]

theorem envelope_pos rate midpoint time :
    0 < envelope rate midpoint time := exp_pos _

/-- Derivative of the manuscript's scalar reference rate in its magnitude variable. -/
noncomputable def referenceSlope (lam u s : ℝ) : ℝ :=
  -lam * s / ((1 + s ^ 2) * sqrt (1 + s ^ 2)) -
    2 * lam * s / ((1 + u ^ 2) * sqrt (1 + u ^ 2))

/-- A positive lower bound on the magnitude of the rate derivative in the slot. -/
noncomputable def referenceMinSlope (lam u : ℝ) : ℝ :=
  lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2))

/-- An upper bound on the magnitude of the rate derivative in the slot. -/
noncomputable def referenceMaxSlope (lam u : ℝ) : ℝ :=
  3 * lam * u / 2 + 3 * lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2))

theorem referenceMinSlope_pos {lam u} (hlam : 0 < lam) (hu : 0 < u) :
    0 < referenceMinSlope lam u := by
  unfold referenceMinSlope
  exact div_pos (mul_pos hlam hu) (PulseGrowth.dampingDenominator_pos u)

/-- Explicit, slot-length-independent bounds on the reference derivative. -/
theorem referenceSlope_bounds {lam u s} (hlam : 0 < lam) (hu : 0 < u)
    (hs : s ∈ Icc (u / 2) (3 * u / 2)) :
    -referenceMaxSlope lam u ≤ referenceSlope lam u s ∧
      referenceSlope lam u s ≤ -referenceMinSlope lam u := by
  have hn : 0 ≤ lam * s := le_of_lt (mul_pos hlam (show 0 < s by linarith [hs.1]))
  have hS : 1 ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
  have hE : lam * s / ((1 + s ^ 2) * sqrt (1 + s ^ 2)) ≤ lam * s := by
    apply (div_le_iff₀ (PulseGrowth.dampingDenominator_pos s)).2
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ (1 + s ^ 2) * sqrt (1 + s ^ 2) by
        calc
          1 = (1 : ℝ) * 1 := by ring
          _ ≤ (1 + s ^ 2) * sqrt (1 + s ^ 2) :=
            mul_le_mul hS (one_le_sqrt.2 hS : 1 ≤ sqrt (1 + s ^ 2)) (by norm_num) (le_of_lt (PulseGrowth.one_add_sq_pos s))) hn]
  have hD : 0 ≤ lam * s / ((1 + s ^ 2) * sqrt (1 + s ^ 2)) :=
    div_nonneg hn (le_of_lt (PulseGrowth.dampingDenominator_pos s))
  have hC : lam * s ≤ 3 * lam * u / 2 := by
    nlinarith [hs.2]
  have hB : 2 * lam * s / ((1 + u ^ 2) * sqrt (1 + u ^ 2)) ≤
      3 * lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2)) := by
    apply (div_le_div_iff_of_pos_right (PulseGrowth.dampingDenominator_pos u)).2
    linarith [hs.2]
  have hA : lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2)) ≤
      2 * lam * s / ((1 + u ^ 2) * sqrt (1 + u ^ 2)) := by
    apply (div_le_div_iff_of_pos_right (PulseGrowth.dampingDenominator_pos u)).2
    nlinarith [hs.1]
  unfold referenceSlope referenceMaxSlope referenceMinSlope
  rw [neg_mul, neg_div]
  constructor <;> linarith

/-- The reference rate expressed in slot time. -/
noncomputable def referenceRate (lam u ell time : ℝ) : ℝ :=
  PulseGrowth.netGrowth lam u (PulseGrowth.slotMagnitude u ell time)

theorem hasDerivAt_referenceRate lam u ell time :
    HasDerivAt (referenceRate lam u ell)
      (referenceSlope lam u (PulseGrowth.slotMagnitude u ell time) * (u / ell)) time := ((fun (s : ℝ) ↦ show HasDerivAt (PulseGrowth.netGrowth lam u) (referenceSlope lam u s) s by
      have hp : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s := by
        simpa using ((hasDerivAt_id s).pow 2).const_add 1
      convert! (((hasDerivAt_const s lam).div (hp.sqrt (ne_of_gt (PulseGrowth.one_add_sq_pos s))) (ne_of_gt (PulseGrowth.radius_pos s))).sub
          ((hp.const_mul lam).div_const ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)))) using 1
      unfold referenceSlope
      rw [Real.sq_sqrt (le_of_lt (PulseGrowth.one_add_sq_pos s))]
      field_simp [ne_of_gt (PulseGrowth.radius_pos s),
        ne_of_gt (PulseGrowth.one_add_sq_pos s),
        ne_of_gt (PulseGrowth.dampingDenominator_pos u)]
      ring) (PulseGrowth.slotMagnitude u ell time)).comp time (show HasDerivAt (PulseGrowth.slotMagnitude u ell) (u / ell) time by
          change HasDerivAt (fun x : ℝ => u / 2 + u * x / ell) (u / ell) time
          convert! (((hasDerivAt_id time).const_mul u).div_const ell).const_add (u / 2) using 1
          simp)

theorem slotMagnitude_mem_interval {u ell time} (hu : 0 ≤ u) (hell : 0 < ell)
    (ht : time ∈ Icc 0 ell) :
    PulseGrowth.slotMagnitude u ell time ∈ Icc (u / 2) (3 * u / 2) := by
  have hq0 : 0 ≤ u * time / ell := div_nonneg (mul_nonneg hu ht.1) (le_of_lt hell)
  have hq1 : u * time / ell ≤ u := by simp_all [div_le_iff₀, mul_le_mul_of_nonneg_left]
  unfold PulseGrowth.slotMagnitude
  constructor <;> linarith

/-- Bounds on the derivative in slot time, uniformly for all positive slot lengths. -/
theorem referenceRate_deriv_bounds {lam u ell time}
    (hlam : 0 < lam) (hu : 0 < u) (hell : 0 < ell) (ht : time ∈ Icc 0 ell) :
    -(u * referenceMaxSlope lam u) / ell ≤ deriv (referenceRate lam u ell) time ∧
      deriv (referenceRate lam u ell) time ≤ -(u * referenceMinSlope lam u) / ell := by
  have hb := referenceSlope_bounds hlam hu (slotMagnitude_mem_interval (le_of_lt hu) hell ht)
  have hA : 0 ≤ u / ell := le_of_lt (div_pos hu hell)
  rw [(hasDerivAt_referenceRate lam u ell time).deriv]
  constructor
  · convert! mul_le_mul_of_nonneg_right hb.1 hA using 1
    ring
  · convert! mul_le_mul_of_nonneg_right hb.2 hA using 1
    ring

/-- Two-sided Gaussian bounds for the actual scalar reference envelope.

All analytic hypotheses of `gaussian_envelope_bounds` are proved here from the
explicit reference formula.  The constants depend on `lam` and `u`, not `ell`.
-/
theorem reference_gaussian_bounds {lam u ell time}
    (hlam : 0 < lam) (hu : 0 < u) (hell : 0 < ell) (ht : time ∈ Icc 0 ell) :
    exp (-(u * referenceMaxSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) ≤
        envelope (referenceRate lam u ell) (ell / 2) time ∧
      envelope (referenceRate lam u ell) (ell / 2) time ≤
        exp (-(u * referenceMinSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) := by
  have hA : Differentiable ℝ (referenceRate lam u ell) :=
    fun x => (hasDerivAt_referenceRate lam u ell x).differentiableAt
  apply (fun {D : Set ℝ} {rate : ℝ → ℝ}
      {midpoint time c C ell : ℝ} (hD : Convex ℝ D)
      (hC : ContinuousOn rate D)
      (hA : DifferentiableOn ℝ rate (interior D))
      (hB : ∀ x ∈ interior D,
        -C / ell ≤ deriv rate x ∧ deriv rate x ≤ -c / ell)
      (hm : midpoint ∈ D) (ht : time ∈ D) (hE : rate midpoint = 0) ↦ show exp (-C * (time - midpoint) ^ 2 / (2 * ell)) ≤ envelope rate midpoint time ∧
        envelope rate midpoint time ≤ exp (-c * (time - midpoint) ^ 2 / (2 * ell)) by
      obtain ⟨hl, hu⟩ := integral_quadratic_bounds hD hC hA hB hm ht hE
      constructor <;> apply exp_le_exp.2
      · convert! hl using 1
        ring
      · convert! hu using 1
        ring) (convex_Icc (0 : ℝ) ell)
    hA.continuous.continuousOn hA.differentiableOn
  · intro x hx
    exact referenceRate_deriv_bounds hlam hu hell (interior_subset hx)
  · constructor <;> linarith
  · exact ht
  · exact PulseGrowth.netGrowth_slot_midpoint lam u ell (ne_of_gt hell)

end NavierStokes.GaussianEnvelope

end
