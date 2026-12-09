module

public import NavierStokes.Scaling
public import NavierStokes.SlotColoring
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Real

@[expose] public section

/-!
# The actual native chart scales

The floor index is the one defined from the manuscript's logarithmic formula
in `SlotColoring`. This module derives the coefficient comparisons in (25),
their reciprocal bounds, the rounded carrier scale, and polynomial/exponential
decay along the actual dyadic sequence.
-/

noncomputable section

namespace NavierStokes.ChartScales

open Filter
open scoped Topology

abbrev Tg : ℝ := SlotColoring.coverGrowth
def Lambda : ℝ := 4 - sqrt 2
def rho : ℝ := log Lambda / log Tg
def kappa : ℝ := 1 / 100000
def radialExponent (h : ℝ) : ℝ := 2 * ((1 + h) * rho - h * kappa)

abbrev Q (n : ℕ) : ℝ := SlotColoring.dyadicQ n
def S (n : ℕ) : ℝ := (n : ℝ) ^ 2
def epsilon (h : ℝ) (n : ℕ) : ℝ := Q n ^ h
abbrev nativeIndex (h : ℝ) (n : ℕ) : ℕ := SlotColoring.nativeIndex h n

def timeCoefficient (h : ℝ) (n : ℕ) : ℝ := Tg ^ nativeIndex h n * Q n ^ (1 + h)
def radialCoefficient (h : ℝ) (n : ℕ) : ℝ :=
  Lambda ^ nativeIndex h n * Q n ^ (radialExponent h / 2)

theorem sqrt_two_lt_two : sqrt (2 : ℝ) < 2 := by aesop

theorem Tg_one_lt : 1 < Tg := by
  unfold Tg SlotColoring.coverGrowth
  linarith [sqrt_nonneg (2 : ℝ)]

theorem Tg_pos : 0 < Tg := lt_trans zero_lt_one Tg_one_lt
theorem log_Tg_pos : 0 < log Tg := SlotColoring.log_coverGrowth_pos

theorem Lambda_two_lt : 2 < Lambda := by
  unfold Lambda
  linarith [sqrt_two_lt_two]

theorem Lambda_pos : 0 < Lambda := lt_trans (by norm_num) Lambda_two_lt
/-- A coarse explicit bound suffices to show that the radial power is positive. -/
theorem rho_lower : (1 / 3 : ℝ) ≤ rho := by
  have hl : log (2 : ℝ) ≤ log Lambda := log_le_log (by norm_num) Lambda_two_lt.le
  have hA := log_le_log Tg_pos (show Tg ≤ (2 : ℝ) ^ 3 by
      unfold Tg SlotColoring.coverGrowth
      norm_num
      linarith [sqrt_two_lt_two])
  rw [log_pow] at hA
  norm_num at hA
  unfold rho
  apply (le_div_iff₀ log_Tg_pos).2
  linarith

theorem rho_pos : 0 < rho := lt_of_lt_of_le (by norm_num) rho_lower

/-- This includes the manuscript's range `0<h<1/2`, and in fact every `h≥0`. -/
theorem radialExponent_pos h (hh : 0 ≤ h) : 0 < radialExponent h := by
  have hm := mul_nonneg hh (sub_nonneg.2 (show kappa < rho by unfold kappa; linarith [rho_lower]).le)
  unfold radialExponent
  linarith [rho_pos]

theorem Q_pos n : 0 < Q n := rpow_pos_of_pos (by norm_num) _

theorem Q_le_one n : Q n ≤ 1 := by
  calc
    Q n ≤ (2 : ℝ) ^ (0 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.2 (Nat.cast_nonneg n))
    _ = 1 := rpow_zero _

theorem S_pos {n} (hn : 1 ≤ n) : 0 < S n := pow_pos (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n)) _

theorem epsilon_pos h n : 0 < epsilon h n := rpow_pos_of_pos (Q_pos n) _

theorem epsilon_le_one h (hh : 0 ≤ h) n : epsilon h n ≤ 1 :=
  rpow_le_one (Q_pos n).le (Q_le_one n) hh

theorem timeCoefficient_pos h n : 0 < timeCoefficient h n :=
  mul_pos (pow_pos Tg_pos _) (rpow_pos_of_pos (Q_pos n) _)

theorem radialCoefficient_pos h n : 0 < radialCoefficient h n :=
  mul_pos (pow_pos Lambda_pos _) (rpow_pos_of_pos (Q_pos n) _)

theorem Tg_rpow_rho : Tg ^ rho = Lambda := by
  rw [rpow_def_of_pos Tg_pos]
  rw [(show log Tg * rho = log Lambda by
      unfold rho
      field_simp [ne_of_gt log_Tg_pos]), exp_log Lambda_pos]

theorem growth_at_nativeArgument h {n} (hn : 1 ≤ n) :
    Tg ^ SlotColoring.nativeArgument h n = Q n ^ (-1 - h) / S n := by
  change Tg ^ (log (Q n ^ (-1 - h) / S n) / log Tg) = _
  rw [rpow_def_of_pos Tg_pos]
  rw [(show log Tg * (log (Q n ^ (-1 - h) / S n) / log Tg) =
      log (Q n ^ (-1 - h) / S n) by field_simp [ne_of_gt log_Tg_pos]), exp_log (div_pos (rpow_pos_of_pos (Q_pos n) _) (S_pos hn) : 0 < Q n ^ (-1 - h) / S n)]

theorem native_power_bounds h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    Tg ^ nativeIndex h n ≤ Q n ^ (-1 - h) / S n ∧
      Q n ^ (-1 - h) / S n ≤ Tg * Tg ^ nativeIndex h n := by
  have lo := rpow_le_rpow_of_exponent_le Tg_one_lt.le (Nat.floor_le (SlotColoring.nativeArgument_nonneg h hh hn))
  have hi := rpow_le_rpow_of_exponent_le Tg_one_lt.le ((Nat.lt_floor_add_one (SlotColoring.nativeArgument h n)).le)
  rw [growth_at_nativeArgument h (by omega), rpow_natCast] at lo
  rw [growth_at_nativeArgument h (by omega), rpow_add Tg_pos,
    rpow_natCast, rpow_one] at hi
  exact ⟨lo, by simpa [SlotColoring.nativeIndex, mul_comm] using hi⟩

theorem target_times_Q (h : ℝ) {n} :
    (Q n ^ (-1 - h) / S n) * Q n ^ (1 + h) = 1 / S n := by
  calc
    (Q n ^ (-1 - h) / S n) * Q n ^ (1 + h) =
        (Q n ^ (-1 - h) * Q n ^ (1 + h)) / S n := by ring
    _ = 1 / S n := by
      rw [← rpow_add (Q_pos n)]
      rw [(show (-1 - h) + (1 + h) = 0 by ring), rpow_zero]

/-- The actual floor index gives the complete `c_i` comparison in (25). -/
theorem timeCoefficient_bounds h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    1 / (Tg * S n) ≤ timeCoefficient h n ∧ timeCoefficient h n ≤ 1 / S n := by
  obtain ⟨hl, hu⟩ := native_power_bounds h hh hn
  have hQ := (rpow_pos_of_pos (Q_pos n) (1 + h)).le
  constructor
  · have hu' := mul_le_mul_of_nonneg_right hu hQ
    rw [target_times_Q] at hu'
    simpa only [div_div, mul_comm] using (show (1 / S n) / Tg ≤ timeCoefficient h n by
        apply (div_le_iff₀ Tg_pos).2
        simpa [timeCoefficient, mul_assoc, mul_comm, mul_left_comm] using hu')
  · grind [target_times_Q, timeCoefficient, mul_le_mul_of_nonneg_right]

/-- The radial coefficient is an exact power of the time coefficient,
with the explicit small-viscosity loss. -/
theorem radialCoefficient_eq h n :
    radialCoefficient h n = epsilon h n ^ (-kappa) * timeCoefficient h n ^ rho := by
  rw [(show epsilon h n ^ (-kappa) = Q n ^ (-h * kappa) by
      unfold epsilon
      rw [← rpow_mul (Q_pos n).le]
      congr 1
      ring), (show timeCoefficient h n ^ rho =
      (Tg ^ nativeIndex h n : ℝ) ^ rho * Q n ^ ((1 + h) * rho) by
      unfold timeCoefficient
      rw [mul_rpow (pow_nonneg Tg_pos.le _) (rpow_nonneg (Q_pos n).le _),
        ← rpow_mul (Q_pos n).le])]
  unfold radialCoefficient
  rw [(fun n ↦ show Lambda ^ n = ((Tg ^ n : ℝ) ^ rho) by
      calc
        Lambda ^ n = (Tg ^ rho) ^ n := by rw [Tg_rpow_rho]
        _ = Tg ^ (rho * (n : ℝ)) := (rpow_mul_natCast Tg_pos.le rho n).symm
        _ = Tg ^ ((n : ℝ) * rho) := by rw [mul_comm]
        _ = (Tg ^ n : ℝ) ^ rho := rpow_natCast_mul Tg_pos.le n rho)]
  rw [(show radialExponent h / 2 = (-h * kappa) + (1 + h) * rho by
      unfold radialExponent
      ring), rpow_add (Q_pos n)]
  ring

/-- The full `M_i` comparison in (25), obtained from the actual native index. -/
theorem radialCoefficient_bounds h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    epsilon h n ^ (-kappa) * S n ^ (-rho) / Lambda ≤ radialCoefficient h n ∧
      radialCoefficient h n ≤ epsilon h n ^ (-kappa) * S n ^ (-rho) := by
  obtain ⟨hcL, hcU⟩ := timeCoefficient_bounds h hh hn
  have hp := (rpow_pos_of_pos (epsilon_pos h n) (-kappa)).le
  have hl := rpow_le_rpow (one_div_nonneg.2 (mul_pos Tg_pos (S_pos (by omega))).le)
    hcL rho_pos.le
  have hu := rpow_le_rpow (timeCoefficient_pos h n).le hcU rho_pos.le
  rw [(fun {n : ℕ} hn ↦ show (1 / (Tg * S n)) ^ rho = S n ^ (-rho) / Lambda by
      rw [div_rpow zero_le_one (mul_pos Tg_pos (S_pos hn)).le, one_rpow,
        mul_rpow Tg_pos.le (S_pos hn).le, Tg_rpow_rho, rpow_neg (S_pos hn).le]
      simp [div_eq_mul_inv]) (by omega)] at hl
  rw [(fun {n : ℕ} hn ↦ show (1 / S n) ^ rho = S n ^ (-rho) by
      rw [div_rpow zero_le_one (S_pos hn).le, one_rpow,
        rpow_neg (S_pos hn).le]
      exact one_div _) (by omega)] at hu
  rw [radialCoefficient_eq]
  constructor
  · simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hl hp
  · exact mul_le_mul_of_nonneg_left hu hp

theorem timeCoefficient_inv_upper h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    (timeCoefficient h n)⁻¹ ≤ Tg * S n := by
  simpa [one_div, inv_inv] using (one_div_le_one_div_of_le (one_div_pos.2 (mul_pos Tg_pos (S_pos (by omega)))) ((timeCoefficient_bounds h hh hn).1))

theorem radialCoefficient_inv_upper h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    (radialCoefficient h n)⁻¹ ≤ Lambda * epsilon h n ^ kappa * S n ^ rho := by
  simpa [rpow_neg (epsilon_pos h n).le, rpow_neg (S_pos (by omega) : 0 < S n).le,
    div_eq_mul_inv, mul_assoc, mul_left_comm] using (one_div_le_one_div_of_le (div_pos (mul_pos (rpow_pos_of_pos (epsilon_pos h n) _)
        (rpow_pos_of_pos (S_pos (by omega)) _)) Lambda_pos : 0 < epsilon h n ^ (-kappa) * S n ^ (-rho) / Lambda) ((radialCoefficient_bounds h hh hn).1))

theorem timeCoefficient_inv_lower h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    S n ≤ (timeCoefficient h n)⁻¹ := by
  simpa [one_div, inv_inv] using (one_div_le_one_div_of_le (timeCoefficient_pos h n) (timeCoefficient_bounds h hh hn).2)

def slotLength (r0 h : ℝ) (n : ℕ) : ℝ := 2 * r0 / timeCoefficient h n

/-- The native slot has length comparable to the actual slow scale `n²`. -/
theorem slotLength_bounds r0 h (hr : 0 ≤ r0) (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    2 * r0 * S n ≤ slotLength r0 h n ∧ slotLength r0 h n ≤ 2 * r0 * Tg * S n := by grind [slotLength, div_eq_mul_inv, mul_assoc, mul_le_mul_of_nonneg_left, timeCoefficient_inv_lower, timeCoefficient_inv_upper]

/-- The carrier is the genuine rounded integer frequency used in the manuscript. -/
def carrier (h : ℝ) (n : ℕ) : ℕ := Scaling.carrierFrequency (epsilon h n)

theorem carrier_viscosity_bounds h (hh : 0 ≤ h) n :
    1 ≤ epsilon h n * (carrier h n : ℝ) ^ 2 ∧
      epsilon h n * (carrier h n : ℝ) ^ 2 ≤ 4 := by
  obtain ⟨hl, hu, h4⟩ := Scaling.order_one_viscosity (epsilon_pos h n) (epsilon_le_one h hh n)
  exact ⟨hl, hu.trans h4⟩

theorem carrier_inv_bounds h (hh : 0 ≤ h) n :
    sqrt (epsilon h n) / 2 ≤ 1 / (carrier h n : ℝ) ∧
      1 / (carrier h n : ℝ) ≤ sqrt (epsilon h n) :=
  Scaling.reciprocal_frequency_bounds (epsilon_pos h n) (epsilon_le_one h hh n)

/-- Every fixed real power of the slow scale is dominated by every positive
power of the actual small-viscosity scale, provided `h>0`. -/
theorem slow_power_epsilon_tendsto_zero h (hh : 0 < h) (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun n => S n ^ a * epsilon h n ^ b) atTop (𝓝 0) := by
  simpa [(fun (h a b : ℝ) n ↦ show S n ^ a * epsilon h n ^ b =
        (n : ℝ) ^ (2 * a) * exp (-(h * b * log 2) * (n : ℝ)) by
      rw [(show S n ^ a = (n : ℝ) ^ (2 * a) by
          simpa [S, Nat.cast_ofNat] using
            (rpow_natCast_mul (Nat.cast_nonneg n) 2 a).symm), (show epsilon h n ^ b = exp (-(h * b * log 2) * (n : ℝ)) by
          unfold epsilon
          rw [← rpow_mul (Q_pos n).le]
          unfold Q SlotColoring.dyadicQ
          rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring)]), Function.comp_def] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
          (2 * a) (h * b * log 2) (mul_pos (mul_pos hh hb) (log_pos (by norm_num)) : 0 < h * b * log 2)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem eventually_slow_power_epsilon_lt h (hh : 0 < h) (a b δ : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, S n ^ a * epsilon h n ^ b < δ :=
  (tendsto_order.1 (slow_power_epsilon_tendsto_zero h hh a b hb)).2 δ hδ

theorem exists_slow_power_epsilon_cutoff h (hh : 0 < h) (a b δ : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, S n ^ a * epsilon h n ^ b < δ :=
  eventually_atTop.1 (eventually_slow_power_epsilon_lt h hh a b δ hb hδ)

/-- The rounding error `1/k`, multiplied by any fixed slow power, also
vanishes along the actual dyadic sequence. -/
theorem slow_power_div_carrier_tendsto_zero h (hh : 0 < h) (a : ℝ) :
    Tendsto (fun n => S n ^ a / (carrier h n : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => div_nonneg (rpow_nonneg (sq_nonneg (n : ℝ)) a) (Nat.cast_nonneg _))
    (g := fun n => S n ^ a * epsilon h n ^ (1 / 2 : ℝ))
  · intro n
    calc
      S n ^ a / (carrier h n : ℝ) = S n ^ a * (1 / (carrier h n : ℝ)) := by ring
      _ ≤ S n ^ a * sqrt (epsilon h n) :=
        mul_le_mul_of_nonneg_left (carrier_inv_bounds h hh.le n).2
          (rpow_nonneg (sq_nonneg (n : ℝ)) a)
      _ = S n ^ a * epsilon h n ^ (1 / 2 : ℝ) := by rw [sqrt_eq_rpow]
  · exact slow_power_epsilon_tendsto_zero h hh a (1 / 2) (by norm_num)

end NavierStokes.ChartScales
