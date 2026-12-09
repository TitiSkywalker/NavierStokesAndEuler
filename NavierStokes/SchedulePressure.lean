module

public import NavierStokes.TailEnergyBounds
public import NavierStokes.NaturalProfile
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.OutgoingTail
public import NavierStokes.PressureDatum
open Real

@[expose] public section

/-!
# The pressure datum of the constructed outgoing angular schedule

This module instantiates the abstract pressure integral with `finalAngular`.
The pressure-neutral angular-moment correction remains a separate operation.
-/

noncomputable section

namespace NavierStokes.SchedulePressure

open Set Filter MeasureTheory
open OutgoingSchedule OutgoingTail
open scoped Topology ContDiff

/-- Squared clock amplitude, taken from the actual angular schedule at `η=0`. -/
noncomputable def clockWeight (d : TailData) (y : ℝ) : ℝ := finalAngular d (y, 0) ^ 2

/-- The shape exponent decreases from one to zero during flattening. -/
noncomputable def shapeExponent (d : TailData) (y : ℝ) : ℝ :=
  1 - sigma ((y - d.core.endpoint) / flattenLength)

/-- The datum computed directly from the complete constructed angular field. -/
noncomputable def axisPressure (d : TailData) (η : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, finalAngular d (y, η) ^ 2

theorem endpoint_pos (d : TailData) : 0 < d.core.endpoint := by grind [Parameters.endpoint, d.core.pulseStart_pos, d.core.pulseLength_pos]

theorem clockWeight_contDiff d : ContDiff ℝ ∞ (clockWeight d) :=
  ((finalAngular_contDiff d).comp (contDiff_id.prodMk contDiff_const)).pow 2

theorem clockWeight_pos d y : 0 < clockWeight d y :=
  sq_pos_of_pos (finalAngular_pos d (y, 0))

theorem shapeExponent_contDiff d : ContDiff ℝ ∞ (shapeExponent d) :=
  contDiff_const.sub (sigma_contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const flattenLength))

theorem shapeExponent_bounds d y :
    0 ≤ shapeExponent d y ∧ shapeExponent d y ≤ 1 := by simp [shapeExponent, sigma_nonneg, sigma_le_one]

theorem clockWeight_ideal d {y} (hy : y ≤ 0) :
    clockWeight d y = d.core.P ^ 2 * exp ((1 / 5 : ℝ) * y) := by
  rw [clockWeight, (show finalAngular d (y, 0) = d.core.P * exp (y / 10) by
      rw [finalAngular_before d 0 (hy.trans (endpoint_pos d).le)]
      simpa [shape] using (angular_ideal (P := d.core.P) (eta := 0)
        (lam := d.core.lam) d.core.dropLength_pos.le hy)), mul_pow, (show exp (y / 10) ^ 2 = exp ((1 / 5 : ℝ) * y) by
      rw [← exp_nat_mul]
      congr 1
      norm_num
      ring)]

theorem shape_eq_exp η :
    shape η = exp (-log (1 + η ^ 2)) := by
  rw [exp_neg, exp_log (by positivity : 0 < 1 + η ^ 2)]
  rfl

theorem angular_square_factorization d y η :
    finalAngular d (y, η) ^ 2 =
      clockWeight d y * PressureDatum.kernel (shapeExponent d y) η := by
  rw [(fun (y η : ℝ) ↦ show finalAngular d (y, η) = finalAngular d (y, 0) *
   exp (-shapeExponent d y * log (1 + η ^ 2)) by
      let s := sigma ((y - d.core.endpoint) / flattenLength)
      unfold finalAngular flattened angular flattenFactor
      dsimp only
      change _ = _
      rw [(show shape (0 : ℝ) = 1 by norm_num [shape]), (show logShape (0 : ℝ) = 0 by norm_num [logShape])]
      simp only [mul_one, zero_sub]
      unfold logShape
      change _ = _
      dsimp only [shapeExponent]
      calc
        _ = (radialAmplitude d.core.P d.core.dropLength d.core.lam y *
          (shape η * exp (s * (log (1 + η ^ 2) - log 2)))) *
            exp (releaseAdjustment d (y - d.releaseStart)) *
              (tailShape d (y - tailStart d) / (1 - d.rho)) := by dsimp [s]; ring
        _ = _ := by rw [(show shape η * exp (s * (log (1 + η ^ 2) - log 2)) =
          exp (s * (-log 2)) * exp (-(1 - s) * log (1 + η ^ 2)) by rw [shape_eq_exp, ← exp_add, (show -log (1 + η ^ 2) + s * (log (1 + η ^ 2) - log 2) =
          s * (-log 2) + -(1 - s) * log (1 + η ^ 2) by ring), exp_add])]; ring) y η, mul_pow]
  change clockWeight d y * _ = clockWeight d y * _
  congr 1
  rw [← exp_nat_mul]
  unfold PressureDatum.kernel
  congr 1
  norm_num
  ring

theorem clockWeight_integrable d : Integrable (clockWeight d) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := d.core.endpoint), integrableOn_union]
  refine ⟨?_, (show IntegrableOn (clockWeight d) (Ioi d.core.endpoint) by
      apply (TailEnergyBounds.energyDensity_integrable_postPulse d 0).mono'
        (clockWeight_contDiff d).continuous.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [norm_eq_abs, abs_of_pos (clockWeight_pos d y)]
      exact le_mul_of_one_le_left (clockWeight_pos d y).le (one_le_exp_iff.2 ((endpoint_pos d).le.trans hy.le) : 1 ≤ exp y))⟩
  rw [← Iic_union_Ioc_eq_Iic (endpoint_pos d).le, integrableOn_union]
  exact ⟨(show IntegrableOn (clockWeight d) (Iic (0 : ℝ)) by
      apply ((integrableOn_exp_mul_Iic (by norm_num : 0 < (1 / 5 : ℝ)) 0).const_mul
        (d.core.P ^ 2)).congr
      filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
      exact (clockWeight_ideal d hy).symm), (clockWeight_contDiff d).continuous.integrableOn_Ioc⟩

/-- The actual schedule discharges all abstract weight/exponent hypotheses. -/
theorem admissible d :
    PressureDatum.Admissible (clockWeight d) (shapeExponent d) 1 where
  cap_nonneg := by norm_num
  integrable := clockWeight_integrable d
  nonneg := fun y => (clockWeight_pos d y).le
  measurable := (shapeExponent_contDiff d).continuous.measurable
  exponent_nonneg := fun y => (shapeExponent_bounds d y).1
  exponent_le := fun y => (shapeExponent_bounds d y).2

theorem axisPressure_eq d :
    axisPressure d = PressureDatum.pressure (clockWeight d) (shapeExponent d) := by
  funext η
  unfold axisPressure PressureDatum.pressure
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => angular_square_factorization d y η

theorem shapeExponent_ideal d {y} (hy : y ≤ 0) :
    shapeExponent d y = 1 := (fun {y : ℝ} (hy : y ≤ d.core.endpoint) ↦ show shapeExponent d y = 1 by
      simp [shapeExponent, sigma_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) flattenLength_pos.le : (y - d.core.endpoint) / flattenLength ≤ 0)]) (hy.trans (endpoint_pos d).le)

theorem angular_square_integrable d η :
    Integrable (fun y => finalAngular d (y, η) ^ 2) := by
  apply (PressureDatum.integrable_kernel (admissible d) η).congr
  exact Eventually.of_forall fun y => (angular_square_factorization d y η).symm

theorem axisPressure_contDiff d : ContDiff ℝ ∞ (axisPressure d) := by
  rw [axisPressure_eq]
  exact PressureDatum.pressure_contDiff (admissible d)

@[simp] theorem axisPressure_even d η :
    axisPressure d (-η) = axisPressure d η := by simp [axisPressure_eq, PressureDatum.pressure_neg]

@[simp] theorem axisPressure_deriv_zero d : deriv (axisPressure d) 0 = 0 := by
  rw [axisPressure_eq]
  exact PressureDatum.deriv_pressure_zero (admissible d)

noncomputable def complexAxisPressure (d : TailData) : ℂ → ℂ :=
  PressureDatum.complexPressure (clockWeight d) (shapeExponent d)

theorem complexAxisPressure_analytic d :
    AnalyticOnNhd ℂ (complexAxisPressure d) PressureDatum.strip :=
  PressureDatum.complexPressure_analytic (admissible d)

@[simp] theorem complexAxisPressure_ofReal d (η : ℝ) :
    complexAxisPressure d (η : ℂ) = (axisPressure d η : ℂ) := by
  rw [axisPressure_eq]
  exact PressureDatum.complexPressure_ofReal _ _ _

end NavierStokes.SchedulePressure
