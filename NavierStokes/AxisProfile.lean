module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.GCongr
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
open Nat

@[expose] public section

/-!
# Algebraic checks for the natural axis profile

These theorems concern the scaled leading equations and the two explicit
truncations in Proposition 5.1 of the candidate manuscript.  They do not
establish convergence of a formal power series, the nonlinear remainder
estimates, the contraction argument, or the full profile's cone margin.
-/

namespace NavierStokes.AxisProfile

noncomputable section

/-- The regular zero-datum formal inverse used in the scaled equations. -/
def radialInverseCoeff (m : ℕ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n / (((n : ℝ) + 1) * ((n : ℝ) + m))

@[simp] theorem radialInverseCoeff_zero m f :
    radialInverseCoeff m f 0 = 0 := rfl

/-- The leading angular series coefficient from Proposition 5.1:
`(-χ/2)^n / (n! (n+1)!)`. -/
def profileCoeff (χ : ℝ) (n : ℕ) : ℝ :=
  (-χ / 2) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))

@[simp] theorem profileCoeff_zero χ : profileCoeff χ 0 = 1 := by
  norm_num [profileCoeff]

/-- The cubic lower truncation in the manuscript, with `t = Yχ/2`. -/
def cubicLower (t : ℝ) : ℝ := 1 - t / 2 + t ^ 2 / 12 - t ^ 3 / 144

/-- The quartic upper truncation for `f₀ + s f₀'`, in the variable `t=s/2`. -/
def quarticUpper (t : ℝ) : ℝ :=
  1 - t + t ^ 2 / 4 - t ^ 3 / 36 + t ^ 4 / 576

/-- A rational positivity certificate for the lower truncation on
`t ≤ 2.05`; the natural application also has `t ≥ 0`. -/
theorem cubicLower_gt_quarter t (ht : t ≤ 41 / 20) :
    1 / 4 < cubicLower t := by
  have h2 : 0 ≤ (41 / 20 - t) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (41 / 20 - t) ^ 3 := pow_nonneg (sub_nonneg.2 ht : 0 ≤ 41 / 20 - t) _
  have hA : cubicLower t =
      cubicLower (41 / 20) +
      (1 / 2 - (41 / 20) / 6 + (41 / 20) ^ 2 / 48) * (41 / 20 - t) +
      (1 / 12 - (41 / 20) / 48) * (41 / 20 - t) ^ 2 +
      (41 / 20 - t) ^ 3 / 144 := by
    unfold cubicLower
    ring
  norm_num [cubicLower] at hA
  unfold cubicLower
  linarith

/-- A direct rational verification of the numerical strict inequality
used for the initial cone margin. -/
theorem quarticUpper_lt_neg_eighteen_hundredths
    t (hlo : 99 / 50 ≤ t) (hhi : t ≤ 2) :
    quarticUpper t < -(18 / 100) := by
  have hA := pow_le_pow_left₀ (show 0 ≤ 1 - t / 2 by linarith) (show 1 - t / 2 ≤ 1 / 100 by linarith) 2
  have hB := pow_le_pow_left₀ (show (0 : ℝ) ≤ 99 / 50 by norm_num) hlo 3
  have hC := pow_le_pow_left₀ (by linarith : 0 ≤ t) hhi 4
  norm_num at hA hB hC
  unfold quarticUpper
  linarith

end

end NavierStokes.AxisProfile

end

-- merged from NavierStokes/AxisSeries.lean
section
@[expose] public section

/-!
# Convergent series for the leading natural axis profile

This module concerns the leading scaled linear equation of Proposition 5.1,
not the nonlinear perturbation or the claimed uniform remainder estimates.
-/

noncomputable section

namespace NavierStokes.AxisSeries

open scoped BigOperators Topology
open Filter Set

/-- Terms of a family of entire factorial-denominator series. -/
def term (k n : ℕ) (t : ℝ) : ℝ :=
  (-t) ^ n / ((n.factorial : ℝ) * ((n + k).factorial : ℝ))

/-- The generalized leading series; the axis profile uses `k=1`. -/
def bessel (k : ℕ) (t : ℝ) : ℝ := ∑' n, term k n t

theorem term_norm_le k n t R (hR : 0 ≤ R) (ht : |t| ≤ R) :
    ‖term k n t‖ ≤ R ^ n / (n.factorial : ℝ) := by
  have hf : (1 : ℝ) ≤ ((n + k).factorial : ℝ) := by
    exact_mod_cast (factorial_pos (n + k))
  calc
    ‖term k n t‖ = |t| ^ n /
        ((n.factorial : ℝ) * ((n + k).factorial : ℝ)) := by
      simp [term, Real.norm_eq_abs]
    _ ≤ R ^ n / ((n.factorial : ℝ) * ((n + k).factorial : ℝ)) := by
      gcongr
    _ ≤ R ^ n / (n.factorial : ℝ) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hR _) (cast_pos.2 (factorial_pos n) : (0 : ℝ) < (n.factorial : ℝ))
      nlinarith

/-- Absolute summability, proved by comparison with the exponential series. -/
theorem summable_term k t : Summable (fun n => term k n t) := Summable.of_norm_bounded
    (Real.summable_pow_div_factorial |t|)
    (fun n => term_norm_le k n t |t| (abs_nonneg t) le_rfl)

theorem summable_term_tail k j t :
    Summable (fun n => term k (n + j) t) := (summable_nat_add_iff j).2 (summable_term k t)

theorem bessel_eq_constant_add_tail k t :
    bessel k t = 1 / (k.factorial : ℝ) + ∑' n, term k (n + 1) t := by
  simpa [bessel, term] using (summable_term k t).tsum_eq_zero_add

/-- Differentiation of the convergent infinite series on every real point. -/
theorem hasDerivAt_bessel k t :
    HasDerivAt (bessel k) (-bessel (k + 1) t) t := by
  let R : ℝ := |t| + 1
  have ht : t ∈ Ioo (-R) R := by grind [neg_abs_le, le_abs_self]
  rw [(show bessel k = fun x =>
      1 / (k.factorial : ℝ) + ∑' n, term k (n + 1) x by
      funext x
      exact bessel_eq_constant_add_tail k x)]
  simpa [tsum_neg, bessel] using (show HasDerivAt (fun x => ∑' n, term k (n + 1) x)
      (∑' n, -term (k + 1) n t) t by
      apply hasDerivAt_tsum_of_isPreconnected
        (u := fun n => R ^ n / (n.factorial : ℝ))
        (g := fun n y => term k (n + 1) y)
        (g' := fun n y => -term (k + 1) n y)
        (t := Ioo (-R) R) (y₀ := t)
        (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
      · intro n y _
        exact (fun (k n : ℕ) t ↦ show HasDerivAt (term k (n + 1)) (-term (k + 1) n t) t by
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            have hf : (n.factorial : ℝ) ≠ 0 := cast_ne_zero.2 (factorial_ne_zero n)
            have hk : ((n + (k + 1)).factorial : ℝ) ≠ 0 :=
              cast_ne_zero.2 (factorial_ne_zero _)
            convert! (((hasDerivAt_id t).fun_neg.fun_pow (n + 1)).div_const
              ((factorial (n + 1) : ℝ) * (factorial (n + 1 + k) : ℝ))) using 1
            simp [term, Nat.add_sub_cancel, factorial_succ, cast_mul,
              cast_add, cast_one, id_eq]
            rw [show n + 1 + k = n + (k + 1) by omega]
            field_simp) k n y
      · intro n y hy
        rw [norm_neg]
        exact term_norm_le (k + 1) n y R (show 0 < R by dsimp [R]; positivity).le
          (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
      · exact ht
      · exact summable_term_tail k 1 t
      · exact ht).const_add (1 / (k.factorial : ℝ))

theorem deriv_bessel k :
    deriv (bessel k) = fun t => -bessel (k + 1) t := by
  funext t
  exact (hasDerivAt_bessel k t).deriv

/-- The leading regular angular profile in the manuscript's scaled radius. -/
def profile (χ Y : ℝ) : ℝ := bessel 1 ((χ / 2) * Y)

theorem profile_eq_tsum χ Y :
    profile χ Y = ∑' n, (-χ * Y / 2) ^ n /
      ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
  unfold profile bessel term
  apply tsum_congr
  intro n
  congr 2
  ring

theorem deriv_profile χ :
    deriv (profile χ) = fun Y => -(χ / 2) * bessel 2 ((χ / 2) * Y) := by
  funext Y
  exact ((fun (χ Y : ℝ) ↦ show HasDerivAt (profile χ) (-(χ / 2) * bessel 2 ((χ / 2) * Y)) Y by
      convert! (hasDerivAt_bessel 1 ((χ / 2) * Y)).comp Y
        ((hasDerivAt_id Y).const_mul (χ / 2)) using 1
      simp [mul_one]
      ring) χ Y).deriv

theorem term_sign k n t :
    term k n t = (-1 : ℝ) ^ n * term k n (-t) := by
  simp [term, neg_neg]
  rw [show -t = (-1 : ℝ) * t by ring, mul_pow]
  ring

/-- Once at least the zeroth term is removed, the remaining magnitudes
decrease on `0 ≤ t ≤ 4`, for every nonnegative factorial offset. -/
theorem magnitude_tail_antitone k j (hj : 1 ≤ j)
    t (ht0 : 0 ≤ t) (ht : t ≤ 4) :
    Antitone (fun n => term k (n + j) (-t)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [show n + 1 + j = (n + j) + 1 by omega, (fun (k n : ℕ) t ↦ show term k (n + 1) t =
        (-t) / (((n : ℝ) + 1) * ((n : ℝ) + k + 1)) * term k n t by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnk : (n : ℝ) + k + 1 ≠ 0 := by positivity
      have hfn : (n.factorial : ℝ) ≠ 0 := cast_ne_zero.2 (factorial_ne_zero n)
      have hfk : ((n + k).factorial : ℝ) ≠ 0 :=
        cast_ne_zero.2 (factorial_ne_zero _)
      simp only [term, show n + 1 + k = (n + k) + 1 by omega,
        factorial_succ, cast_mul, cast_add, cast_one, pow_succ]
      field_simp)]
  simp only [neg_neg]
  apply mul_le_of_le_one_left (show 0 ≤ term k (n + j) (-t) by
      unfold term
      simp only [neg_neg]
      positivity)
  apply (div_le_one (show 0 < (((n + j : ℕ) : ℝ) + 1) * (((n + j : ℕ) : ℝ) + k + 1) by positivity)).2
  have hnj : (1 : ℝ) ≤ ((n + j : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n + j by omega)
  have hk : (0 : ℝ) ≤ k := cast_nonneg k
  have hA := mul_le_mul (show (2 : ℝ) ≤ ((n + j : ℕ) : ℝ) + 1 by linarith) (show (2 : ℝ) ≤ ((n + j : ℕ) : ℝ) + k + 1 by linarith) (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ ((n + j : ℕ) : ℝ) + 1)
  linarith

/-- A uniform positive lower bound for the actual infinite leading series. -/
theorem bessel_one_gt_quarter t (ht0 : 0 ≤ t) (ht : t ≤ 41 / 20) :
    1 / 4 < bessel 1 t := by
  exact lt_of_lt_of_le (AxisProfile.cubicLower_gt_quarter t ht)
    ((show AxisProfile.cubicLower t ≤ bessel 1 t by
        have hs := (summable_term 1 t).sum_add_tsum_nat_add 4
        rw [(show (∑ n ∈ Finset.range 4, term 1 n t) = AxisProfile.cubicLower t by
            norm_num [Finset.sum_range_succ, term, AxisProfile.cubicLower, factorial_succ]
            ring)] at hs
        have ht' := (show 0 ≤ ∑' n, term 1 (n + 4) t by
            have hA : (fun n => term 1 (n + 4) t) =
                fun n => (-1 : ℝ) ^ n * term 1 (n + 4) (-t) := by
              funext n
              rw [term_sign, pow_add]
              norm_num
            have hs := (summable_term_tail 1 4 t).hasSum
            rw [hA] at hs
            simpa [hA, mul_zero, Finset.range_zero, Finset.sum_empty] using (Antitone.alternating_series_le_tendsto hs.tendsto_sum_nat
                ((magnitude_tail_antitone 1 4 (by norm_num) t ht0 (by linarith) : Antitone (fun n => term 1 (n + 4) (-t)))) 0))
        unfold bessel
        linarith))

/-- Positivity on the entire axis interval requested in Proposition 5.1,
for the leading profile rather than its nonlinear perturbation. -/
theorem profile_gt_quarter χ Y (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 41 / 10) : 1 / 4 < profile χ Y := by
  apply bessel_one_gt_quarter
  · positivity
  · linarith [mul_nonneg (sub_nonneg.2 hχ1) hY0]

/-- Every odd-length truncation with at least one term is an upper bound
on the actual series on this interval. -/
theorem bessel_le_odd_partial_sum k j (hj : 1 ≤ j) (hodd : Odd j)
    t (ht0 : 0 ≤ t) (ht : t ≤ 4) :
    bessel k t ≤ ∑ n ∈ Finset.range j, term k n t := by
  have hs := (summable_term k t).sum_add_tsum_nat_add j
  have hA := (show 0 ≤ ∑' n, (-1 : ℝ) ^ n * term k (n + j) (-t) by
      exact (Antitone.alternating_series_le_tendsto (show Summable (fun n => (-1 : ℝ) ^ n * term k (n + j) (-t)) by
            apply Summable.of_norm_bounded
              ((summable_nat_add_iff j).2 ((fun t ↦ show Summable (fun n => ‖term k n t‖) by
                  apply Summable.of_norm_bounded
                    (Real.summable_pow_div_factorial |t|)
                  intro n
                  simpa [norm_norm] using term_norm_le k n t |t| (abs_nonneg t) le_rfl) (-t)))
            intro n
            simp).hasSum.tendsto_sum_nat
          (magnitude_tail_antitone k j hj t ht0 ht) 0))
  rw [(show (∑' n, term k (n + j) t) =
      -(∑' n, (-1 : ℝ) ^ n * term k (n + j) (-t)) by
      simp_rw [(show ∀ n, term k (n + j) t =
        -((-1 : ℝ) ^ n * term k (n + j) (-t)) by
          intro n
          rw [term_sign, pow_add, hodd.neg_one_pow]
          ring)]
      rw [tsum_neg])] at hs
  unfold bessel
  linarith

/-- The exact leading profile has the stated `2.36` slope margin at `Y=4`
when `χ≥0.99`. No perturbation estimate is asserted. -/
theorem profile_log_slope_at_four χ (hχ0 : 99 / 100 ≤ χ) (hχ1 : χ ≤ 1) :
    236 / 100 < -8 * deriv (profile χ) 4 / profile χ 4 := by
  have h := (fun t (ht0 : 99 / 50 ≤ t) (ht1 : t ≤ 2) ↦ show 236 / 100 < -2 * t * deriv (bessel 1) t / bessel 1 t by
      have hB := (fun ht0 ht ↦ show bessel 1 t ≤ 1 by
          simpa [Finset.sum_range_succ, term] using (bessel_le_odd_partial_sum 1 1 (by norm_num) (by norm_num) t ht0 ht)) (by linarith) (by linarith)
      have hA := (show bessel 0 t < -(18 / 100) by
          have h := bessel_le_odd_partial_sum 0 5 (by norm_num) ⟨2, by norm_num⟩ t
            (by linarith) (by linarith)
          rw [(show (∑ n ∈ Finset.range 5, term 0 n t) = AxisProfile.quarticUpper t by
              norm_num [Finset.sum_range_succ, term, AxisProfile.quarticUpper, factorial_succ]
              ring)] at h
          exact lt_of_le_of_lt h (AxisProfile.quarticUpper_lt_neg_eighteen_hundredths t ht0 ht1))
      rw [← (show bessel 1 t + t * deriv (bessel 1) t = bessel 0 t by
          rw [deriv_bessel, (fun k t ↦ show bessel k t = ((k : ℝ) + 1) * bessel (k + 1) t - t * bessel (k + 2) t by
              rw [bessel_eq_constant_add_tail k t, bessel_eq_constant_add_tail (k + 1) t,
                (show (∑' n, term k (n + 1) t) =
                  ((k : ℝ) + 1) * (∑' n, term (k + 1) (n + 1) t) -
                  t * (∑' n, term (k + 2) n t) by
                    calc
                      _ = ∑' n, (((k : ℝ) + 1) * term (k + 1) (n + 1) t -
                          t * term (k + 2) n t) := tsum_congr (fun n => (fun (k n : ℕ) t ↦ show term k (n + 1) t = ((k : ℝ) + 1) * term (k + 1) (n + 1) t -
                        t * term (k + 2) n t by
                              have hn : (n : ℝ) + 1 ≠ 0 := by positivity
                              have hnk : (n : ℝ) + k + 1 ≠ 0 := by positivity
                              have hC : (n : ℝ) + k + 1 + 1 ≠ 0 := by positivity
                              have hfn : (n.factorial : ℝ) ≠ 0 := cast_ne_zero.2 (factorial_ne_zero n)
                              have hfk : ((n + k).factorial : ℝ) ≠ 0 :=
                                cast_ne_zero.2 (factorial_ne_zero _)
                              simp [term, show n + 1 + k = (n + k) + 1 by omega,
                                show n + 1 + (k + 1) = (n + k) + 1 + 1 by omega,
                                show n + (k + 2) = (n + k) + 1 + 1 by omega,
                                factorial_succ, cast_mul, cast_add, cast_one]
                              field_simp; ring) k n t)
                      _ = _ := by
                        rw [((summable_term_tail (k + 1) 1 t).mul_left ((k : ℝ) + 1)).tsum_sub
                          ((summable_term (k + 2) t).mul_left t), tsum_mul_left, tsum_mul_left]), (show 1 / (k.factorial : ℝ) = ((k : ℝ) + 1) * (1 / ((k + 1).factorial : ℝ)) by
                    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
                    have hf : (k.factorial : ℝ) ≠ 0 := cast_ne_zero.2 (factorial_ne_zero k)
                    simp [factorial_succ, cast_mul, cast_add, cast_one]
                    field_simp)]
              unfold bessel
              ring) 0 t]
          norm_num
          ring)] at hA
      apply (lt_div_iff₀ (show 0 < bessel 1 t by
          have h := bessel_one_gt_quarter t (by linarith) (by linarith)
          linarith)).2
      linarith) ((χ / 2) * 4) (by linarith) (by linarith)
  rw [deriv_bessel] at h
  rw [deriv_profile]
  unfold profile
  convert! h using 1
  ring

end NavierStokes.AxisSeries

end

end
