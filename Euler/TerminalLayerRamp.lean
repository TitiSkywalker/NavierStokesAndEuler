module

public import Euler.InitialTimePrimitive
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Real

@[expose] public section

/-!
An explicit smooth terminal-layer trial profile.  Its endpoint values are
zero and one, and its squared value/derivative integrals are at most `2/L`
and `2*L` when `L*T ≥ 1`.  These are the same energy bounds needed for the
piecewise linear terminal ramp in the activation argument.
-/

noncomputable section

namespace EulerTerminalLayerRamp

open Set MeasureTheory

def ramp (T L t : ℝ) : ℝ :=
  (exp (L * (t - T)) - exp (-L * T)) / (1 - exp (-L * T))

def rampDerivative (T L t : ℝ) : ℝ :=
  L * exp (L * (t - T)) / (1 - exp (-L * T))

theorem denominator_lower {T L} (hLT : 1 ≤ L * T) :
    (1 / 2 : ℝ) ≤ 1 - exp (-L * T) := by
  linarith only [(show exp (L * T) * exp (-L * T) = 1 by
      rw [← exp_add]
      rw [show L * T + -L * T = 0 by ring, exp_zero]), (mul_le_mul_of_nonneg_right (show 2 ≤ exp (L * T) by linarith only [add_one_le_exp (L * T), hLT]) (exp_nonneg (-L * T)))]

theorem denominator_pos {T L} (hLT : 1 ≤ L * T) :
    0 < 1 - exp (-L * T) := lt_of_lt_of_le (by norm_num) (denominator_lower hLT)

@[simp] theorem ramp_initial T L : ramp T L 0 = 0 := by
  simp [ramp, mul_neg]

theorem ramp_terminal {T L} (hLT : 1 ≤ L * T) : ramp T L T = 1 := by
  simp only [ramp, sub_self, mul_zero, exp_zero]
  exact div_self (denominator_pos hLT).ne'

theorem ramp_hasDerivAt T L t : HasDerivAt (ramp T L) (rampDerivative T L t) t := by
  change HasDerivAt
    (fun s => (exp (L * (s - T)) - exp (-L * T)) / (1 - exp (-L * T)))
    (L * exp (L * (t - T)) / (1 - exp (-L * T))) t
  simpa [id_eq, mul_one, mul_comm] using
    (((((hasDerivAt_id t).sub_const T).const_mul L).exp).sub_const
      (exp (-L * T))).div_const (1 - exp (-L * T))

theorem ramp_continuous T L : Continuous (ramp T L) :=
  continuous_iff_continuousAt.2 fun t => (ramp_hasDerivAt T L t).continuousAt

theorem rampDerivative_continuous T L : Continuous (rampDerivative T L) := by
  unfold rampDerivative
  fun_prop

theorem ramp_nonneg {T L t} (hL : 0 ≤ L) (hLT : 1 ≤ L * T)
    (ht : 0 ≤ t) : 0 ≤ ramp T L t := by
  apply div_nonneg _ (denominator_pos hLT).le
  apply sub_nonneg.2 (exp_le_exp.2 _)
  linarith only [mul_nonneg hL ht]

theorem ramp_sq_le {T L t} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) (ht : 0 ≤ t) :
    ramp T L t ^ 2 ≤ 4 * exp (2 * L * (t - T)) := by
  simpa [mul_pow, (show exp (L * (t - T)) ^ 2 = exp (2 * L * (t - T)) by
      rw [pow_two, ← exp_add]
      congr 1
      ring), show (2 : ℝ) ^ 2 = 4 by norm_num] using (pow_le_pow_left₀ (ramp_nonneg hL hLT ht) ((fun {T L t : ℝ} (hLT : 1 ≤ L * T) ↦ show ramp T L t ≤ 2 * exp (L * (t - T)) by
      apply (div_le_iff₀ (denominator_pos hLT)).2
      linarith only [(mul_le_mul_of_nonneg_right (denominator_lower hLT)
          (exp_nonneg (L * (t - T)))), exp_nonneg (-L * T)]) (t := t) hLT) 2)

theorem exp_kernel_integral_le {T L} (hL : 0 < L) :
    (∫ t in 0..T, exp (2 * L * (t - T))) ≤ 1 / (2 * L) := by
  calc
    (∫ t in 0..T, exp (2 * L * (t - T))) =
        (1 - exp (2 * L * (0 - T))) / (2 * L) := by
      rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (fun t ↦ show HasDerivAt
            (fun s => exp (2 * L * (s - T)) / (2 * L))
            (exp (2 * L * (t - T))) t by
            simpa [id_eq, mul_one,
              mul_div_cancel_right₀ _ (show 2 * L ≠ 0 by positivity)] using
              (((((hasDerivAt_id t).sub_const T).const_mul (2 * L)).exp).div_const (2 * L))) t)
          ((continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 T)), sub_self, mul_zero, exp_zero, sub_div]
    _ ≤ 1 / (2 * L) := div_le_div_of_nonneg_right
      (sub_le_self _ (exp_nonneg _)) (by positivity)

theorem ramp_energy {T L} (hT : 0 ≤ T) (hL : 0 < L) (hLT : 1 ≤ L * T) :
    (∫ t in 0..T, ramp T L t ^ 2) ≤ 2 / L := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((ramp_continuous T L).pow 2).intervalIntegrable 0 T)
    ((continuous_const.mul (by fun_prop : Continuous (fun t => Real.exp (2 * L * (t - T))))).intervalIntegrable (a := 0) (b := T))
    (fun t ht => ramp_sq_le hL.le hLT ht.1)
  change (∫ t in 0..T, ramp T L t ^ 2) ≤
    ∫ t in 0..T, 4 * exp (2 * L * (t - T)) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    (∫ t in 0..T, ramp T L t ^ 2) ≤ 4 * (∫ t in 0..T, exp (2 * L * (t - T))) := hi
    _ ≤ 4 * (1 / (2 * L)) := mul_le_mul_of_nonneg_left (exp_kernel_integral_le hL) (by norm_num)
    _ = 2 / L := by ring

theorem rampDerivative_energy {T L} (hT : 0 ≤ T) (hL : 0 < L)
    (hLT : 1 ≤ L * T) :
    (∫ t in 0..T, rampDerivative T L t ^ 2) ≤ 2 * L := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((rampDerivative_continuous T L).pow 2).intervalIntegrable 0 T)
    ((continuous_const.mul (show Continuous (fun t => exp (2 * L * (t - T))) by fun_prop)).intervalIntegrable (a := 0) (b := T))
    (fun t _ => (fun {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) ↦ show rampDerivative T L t ^ 2 ≤ (4 * L ^ 2) * exp (2 * L * (t - T)) by
        have rampDerivative_nonneg {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) :
            0 ≤ rampDerivative T L t := div_nonneg (mul_nonneg hL (exp_nonneg _)) (denominator_pos hLT).le
        simpa [mul_pow, (show exp (L * (t - T)) ^ 2 = exp (2 * L * (t - T)) by
            rw [pow_two, ← exp_add]
            congr 1
            ring), show (2 : ℝ) ^ 2 = 4 by norm_num] using (pow_le_pow_left₀ (rampDerivative_nonneg (t := t) hL hLT)
            ((fun {T L t : ℝ} (hL : 0 ≤ L) (hLT : 1 ≤ L * T) ↦ show rampDerivative T L t ≤ 2 * L * exp (L * (t - T)) by
                apply (div_le_iff₀ (denominator_pos hLT)).2
                linarith only [(mul_le_mul_of_nonneg_right (denominator_lower hLT)
                    (mul_nonneg hL (exp_nonneg (L * (t - T)))))]) (t := t) hL hLT) 2)) (t := t) hL.le hLT)
  change (∫ t in 0..T, rampDerivative T L t ^ 2) ≤
    ∫ t in 0..T, (4 * L ^ 2) * exp (2 * L * (t - T)) at hi
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    (∫ t in 0..T, rampDerivative T L t ^ 2) ≤
        (4 * L ^ 2) * (∫ t in 0..T, exp (2 * L * (t - T))) := hi
    _ ≤ (4 * L ^ 2) * (1 / (2 * L)) :=
      mul_le_mul_of_nonneg_left (exp_kernel_integral_le hL) (by positivity)
    _ = 2 * L := by field_simp; ring

end EulerTerminalLayerRamp
