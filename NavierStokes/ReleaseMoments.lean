module

public import NavierStokes.UniformAngularReset
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
open Real

@[expose] public section

/-!
# Actual angular history through the release and terminal tail

The corrected angular field has the exact initial moment required by the
release controller. Matching derivatives and initial values identifies its
actual integral with each constructed lag solution. The terminal identity
then gives the vanishing renormalized angular moment.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset

namespace NavierStokes.ReleaseMoments
open scoped Topology ContDiff

noncomputable def correctedWeight (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  exp (3 * y / 2) * correctedAngular d c (y, eta)

noncomputable def history (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  (5 / 8) * d.core.P * shape eta + primitive (correctedWeight d c eta) y

noncomputable def releaseWeight (d : TailData) (y : ℝ) : ℝ :=
  exp (3 * y / 2) * finalAngular d (y, 0)

theorem releaseWeight_contDiff d : ContDiff ℝ ∞ (releaseWeight d) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((finalAngular_contDiff d).comp (contDiff_id.prodMk contDiff_const))

theorem correctedWeight_contDiff d c
    (hc : ContDiff ℝ ∞ c) eta : ContDiff ℝ ∞ (correctedWeight d c eta) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp.mul
    ((correctedAngular_contDiff d c hc).comp (contDiff_id.prodMk contDiff_const))

theorem corrected_eq_release d c eta {y}
    (hy : d.releaseStart ≤ y) : correctedAngular d c (y, eta) = finalAngular d (y, 0) := by grind [correctedAngular_unchanged, finalAngular_eta_independent, releaseStart_gt_flattenEnd]

theorem correctedWeight_eq_release d c eta {y}
    (hy : d.releaseStart ≤ y) : correctedWeight d c eta y = releaseWeight d y := by
  unfold correctedWeight releaseWeight
  rw [corrected_eq_release d c eta hy]

theorem correctedWeight_ideal d c eta {y}
    (hy : y ≤ 0) : correctedWeight d c eta y =
      (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * y) := by
  unfold correctedWeight
  rw [correctedAngular_unchanged d c eta (show y ∉ Ioo (d.releaseStart - 4) d.releaseStart by
      intro hw
      linarith [flattenEnd_pos d, last_four_after_flatten d, hw.1])]
  exact full_weight_ideal d eta hy

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem history_hasDerivAt eta y :
    HasDerivAt (history d w.coefficients eta) (correctedWeight d w.coefficients eta y) y :=
  (primitive_hasDerivAt (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous y).const_add _

theorem history_integrable eta {y} (hy : 0 ≤ y) :
    IntegrableOn (correctedWeight d w.coefficients eta) (Iic y) :=
  (history_from_ideal_prefix d eta _
    (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous
    (fun _ ht => correctedWeight_ideal d w.coefficients eta ht) hy).1

theorem history_eq_integral eta {y} (hy : 0 ≤ y) :
    history d w.coefficients eta y = ∫ t in Iic y, correctedWeight d w.coefficients eta t :=
  (history_from_ideal_prefix d eta _
    (correctedWeight_contDiff d w.coefficients w.smooth eta).continuous
    (fun _ ht => correctedWeight_ideal d w.coefficients eta ht) hy).2.symm

theorem history_at_release eta :
    history d w.coefficients eta d.releaseStart = releaseWeight d d.releaseStart / (1 - d.core.lam) := by
  change correctedHistory d w.coefficients eta = _
  rw [w.exact_endpoint eta]
  unfold releaseWeight baseWeight
  rw [finalAngular_uniform_wait d 0 (releaseStart_gt_flattenEnd d).le le_rfl]
  field_simp [show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]]

theorem history_hasDerivAt_release eta {y} (hy : d.releaseStart ≤ y) :
    HasDerivAt (history d w.coefficients eta) (releaseWeight d y) y := by
  rw [← correctedWeight_eq_release d w.coefficients eta hy]
  exact history_hasDerivAt w eta y

theorem history_eta_independent eta eta' {y} (hy : d.releaseStart ≤ y) :
    history d w.coefficients eta y = history d w.coefficients eta' y := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => history_hasDerivAt_release w eta ((uIcc_of_le hy ▸ ht).1))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable d.releaseStart y)
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => history_hasDerivAt_release w eta' ((uIcc_of_le hy ▸ ht).1))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable d.releaseStart y)
  rw [history_at_release w eta] at hi
  rw [history_at_release w eta'] at hi'
  linarith

theorem history_deriv_eta_zero {y} (hy : d.releaseStart ≤ y) eta :
    deriv (history d w.coefficients · y) eta = 0 := by
  rw [(funext (history_eta_independent w · 0 hy) : (history d w.coefficients · y) =
      fun _ => history d w.coefficients 0 y), deriv_const]

end ResetWitness

theorem releaseWeight_hasDerivAt d {y} (hy : d.releaseStart ≤ y) :
    HasDerivAt (releaseWeight d) (releaseWeight d y * (1 + profileSlope d y)) y := by
  have he := (((hasDerivAt_id y).const_mul 3).div_const 2).exp
  have hp := he.mul (finalAngular_hasDerivAt_on_release d 0 hy)
  convert! hp using 1
  dsimp [releaseWeight]
  ring

noncomputable def momentCandidate (d : TailData) (q : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 + q y) * releaseWeight d y / (1 - d.h)

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem history_eq_candidate eta q {a y}
    (ha : d.releaseStart ≤ a) (hay : a ≤ y)
    (hq : ∀ t ∈ Icc a y,
      HasDerivAt q (-profileSlope d t - d.h - (1 + profileSlope d t) * q t) t)
    (hinit : history d w.coefficients eta a = momentCandidate d q a) :
    history d w.coefficients eta y = momentCandidate d q y := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => history_hasDerivAt_release w eta (ha.trans (uIcc_of_le hay ▸ ht).1))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable a y)
  have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (fun d q {y : ℝ}
      (hy : d.releaseStart ≤ y)
      (hq : HasDerivAt q (-profileSlope d y - d.h - (1 + profileSlope d y) * q y) y) ↦ show HasDerivAt (momentCandidate d q) (releaseWeight d y) y by
        have hp := ((hq.const_add 1).mul (releaseWeight_hasDerivAt d hy)).div_const (1 - d.h)
        convert! hp using 1
        field_simp [d.one_sub_h_pos.ne'] ; ring) d q (ha.trans (uIcc_of_le hay ▸ ht).1)
      (hq t (uIcc_of_le hay ▸ ht)))
    ((releaseWeight_contDiff d).continuous.intervalIntegrable a y)
  rw [hinit] at hi
  linarith

end ResetWitness

theorem profileSlope_before_tail d {y} (hy : y ≤ tailStart d) :
    profileSlope d y = releaseSlope d (y - d.releaseStart) := by
  simp [profileSlope, (fun {t : ℝ} (ht : t ≤ 0) ↦ show tailShapeDeriv d t = 0 by
      unfold tailShapeDeriv
      rw [sigma_derivative_zero_left (by linarith : (t - 1) / 2 < 0), mul_zero]) (by linarith : y - tailStart d ≤ 0)]

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem history_release eta {y}
    (hy : d.releaseStart ≤ y) (hy' : y ≤ d.releaseStart + d.rampEnd) :
    history d w.coefficients eta y =
      momentCandidate d (fun t => releaseLag d (t - d.releaseStart)) y := by
  apply history_eq_candidate w eta _ le_rfl hy
  · intro t ht
    apply (fun d {y : ℝ} (hy : y ≤ tailStart d) ↦ show HasDerivAt (fun t => releaseLag d (t - d.releaseStart))
        (-profileSlope d y - d.h - (1 + profileSlope d y) * releaseLag d (y - d.releaseStart)) y by
        have releaseLag_hasDerivAt (t : ℝ) :
         HasDerivAt (releaseLag d)
         (-releaseSlope d t - d.h - (1 + releaseSlope d t) * releaseLag d t) t := linearLag_hasDerivAt (releaseRate_contDiff d).continuous
            (releaseSource_contDiff d).continuous (initialLag d) t
        simpa [profileSlope_before_tail d hy, comp_def, id_eq, mul_one] using ((releaseLag_hasDerivAt (y - d.releaseStart)).comp y
            ((hasDerivAt_id y).sub_const d.releaseStart)))
    dsimp [tailStart]
    linarith [ht.2, decayHold_pos d]
  · rw [history_at_release w eta]
    unfold momentCandidate
    dsimp
    rw [sub_self, releaseLag_initial]
    unfold initialLag
    field_simp [d.one_sub_h_pos.ne', show 1 - d.core.lam ≠ 0 by linarith [d.core.lam_lt]] ; ring

theorem history_hold eta {y}
    (hy : d.releaseStart + d.rampEnd ≤ y) (hy' : y ≤ tailStart d) :
    history d w.coefficients eta y =
      momentCandidate d (fun t => holdLag d (t - (d.releaseStart + d.rampEnd))) y := by
  apply history_eq_candidate w eta _ (by linarith [d.rampEnd_pos]) hy
  · intro t ht
    convert! ((holdLag_hasDerivAt d (t - (d.releaseStart + d.rampEnd))).comp t
        ((hasDerivAt_id t).sub_const (d.releaseStart + d.rampEnd))) using 1
    rw [(show profileSlope d t = -d.h by
        rw [profileSlope_before_tail d (ht.2.trans hy')]
        exact releaseSlope_late d (by linarith [ht.1]))]
    ring
  · rw [history_release w eta (by linarith [d.rampEnd_pos]) le_rfl]
    unfold momentCandidate
    dsimp
    rw [sub_self, (holdLag_matches d).1]
    congr 2
    congr 1
    ring_nf

theorem history_tail eta {y} (hy : tailStart d ≤ y) :
    history d w.coefficients eta y =
      momentCandidate d (fun t => tailLag d (t - tailStart d)) y := by
  apply history_eq_candidate w eta _ (tailStart_gt_release d).le hy
  · intro t ht
    convert! ((tailLag_hasDerivAt d (t - tailStart d)).comp t
        ((hasDerivAt_id t).sub_const (tailStart d))) using 1
    rw [profileSlope_tail d ht.1]
    unfold tailRate tailLogSlope
    ring
  · rw [history_hold w eta (by dsimp [tailStart]; linarith [decayHold_pos d]) le_rfl]
    unfold momentCandidate
    dsimp
    rw [(show tailStart d - (d.releaseStart + d.rampEnd) = decayHold d by
        dsimp [tailStart]
        ring), sub_self, (holdLag_matches d).2]

end ResetWitness

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem history_eventual_power eta {y} (hy : tailEnd d ≤ y) :
    history d w.coefficients eta y = releaseWeight d y / (1 - d.h) := by
  have ht : tailStart d ≤ y := by dsimp [tailEnd] at hy; linarith
  rw [history_tail w eta ht]
  simp [momentCandidate, (fun d {t : ℝ} (ht : 3 ≤ t) ↦ show tailLag d t = 0 by
      simp [tailLag, tailNumerator, (show primitive (weightedTailDerivative d) t = primitive (weightedTailDerivative d) 3 by
          simpa [mul_zero, add_zero] using (primitive_increment (g := weightedTailDerivative d)
              (weightedTailDerivative_contDiff d).continuous 3 t 0 (by
                intro u hu
                simp [weightedTailDerivative, (fun {t : ℝ} ht ↦ show tailShapeDeriv d t = 0 by
                    exact (show IsLocalMax (tailShape d) t by
                        filter_upwards [] with u
                        rw [tailShape_late d ht]
                        exact (tailShape_bounds d u).2).hasDerivAt_eq_zero (tailShape_hasDerivAt d t)) ((uIcc_of_le ht ▸ hu).1)])))]) d (by dsimp [tailEnd] at hy; linarith : 3 ≤ y - tailStart d)]

end ResetWitness

noncomputable def normalizedLag (d : TailData) (c : ℝ → Coeff) (eta y : ℝ) : ℝ :=
  (1 - d.h) * history d c eta y / releaseWeight d y - 1

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem normalizedLag_eq_of_history eta q y
    (heq : history d w.coefficients eta y = momentCandidate d q y) :
    normalizedLag d w.coefficients eta y = q y := by
  unfold normalizedLag
  rw [heq]
  unfold momentCandidate
  have releaseWeight_pos (d : TailData) (y : ℝ) : 0 < releaseWeight d y := mul_pos (exp_pos _) (finalAngular_pos d _)
  field_simp [(releaseWeight_pos d y).ne', d.one_sub_h_pos.ne'] ; ring

theorem normalizedLag_release eta {y}
    (hy : d.releaseStart ≤ y) (hy' : y ≤ d.releaseStart + d.rampEnd) :
    normalizedLag d w.coefficients eta y = releaseLag d (y - d.releaseStart) :=
  normalizedLag_eq_of_history w eta _ y (history_release w eta hy hy')

theorem normalizedLag_hold eta {y}
    (hy : d.releaseStart + d.rampEnd ≤ y) (hy' : y ≤ tailStart d) :
    normalizedLag d w.coefficients eta y = holdLag d (y - (d.releaseStart + d.rampEnd)) :=
  normalizedLag_eq_of_history w eta _ y (history_hold w eta hy hy')

theorem normalizedLag_tail eta {y} (hy : tailStart d ≤ y) :
    normalizedLag d w.coefficients eta y = tailLag d (y - tailStart d) :=
  normalizedLag_eq_of_history w eta _ y (history_tail w eta hy)

end ResetWitness

noncomputable def powerWeight (d : TailData) (y : ℝ) : ℝ :=
  powerConstant d * exp ((1 - d.h) * y)

theorem weighted_power d y :
    exp (3 * y / 2) * (powerConstant d * exp (-(1 / 2 + d.h) * y)) = powerWeight d y := by
  rw [mul_left_comm, ← exp_add]
  unfold powerWeight
  congr 2
  ring

theorem correctedWeight_eq_power d c eta
    {y} (hy : tailEnd d ≤ y) : correctedWeight d c eta y = powerWeight d y := by
  rw [correctedWeight_eq_release d c eta (show d.releaseStart ≤ y by
      have ht := tailStart_gt_release d
      dsimp [tailEnd] at hy
      linarith)]
  unfold releaseWeight
  rw [finalAngular_eventual_power d 0 hy]
  exact weighted_power d y

theorem tailEnd_pos d : 0 < tailEnd d := by
  have hR : 0 < d.releaseStart := (flattenEnd_pos d).trans (releaseStart_gt_flattenEnd d)
  have ht := tailStart_gt_release d
  dsimp [tailEnd]
  linarith

theorem powerWeight_integrable d y : IntegrableOn (powerWeight d) (Iic y) :=
  (integrableOn_exp_mul_Iic d.one_sub_h_pos y).const_mul (powerConstant d)

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem renormalized_log_integrable eta :
    Integrable (fun y => correctedWeight d w.coefficients eta y - powerWeight d y) := by
  have hi : IntegrableOn (fun y => correctedWeight d w.coefficients eta y - powerWeight d y)
      (Iic (tailEnd d)) :=
    (history_integrable w eta (tailEnd_pos d).le).sub (powerWeight_integrable d _)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro y hy
  rw [correctedWeight_eq_power d w.coefficients eta (le_of_lt (not_le.1 hy)), sub_self]

theorem renormalized_log_integral eta :
    (∫ y, correctedWeight d w.coefficients eta y - powerWeight d y) = 0 := by
  rw [← (show (∫ y in Iic (tailEnd d), correctedWeight d w.coefficients eta y - powerWeight d y) =
      ∫ y, correctedWeight d w.coefficients eta y - powerWeight d y by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [correctedWeight_eq_power d w.coefficients eta (le_of_lt (not_le.1 hy)), sub_self]), integral_sub (history_integrable w eta (tailEnd_pos d).le) (powerWeight_integrable d _),
    ← history_eq_integral w eta (tailEnd_pos d).le, history_eventual_power w eta le_rfl,
    (fun d {y : ℝ} (hy : tailEnd d ≤ y) ↦ show releaseWeight d y = powerWeight d y by
        unfold releaseWeight
        rw [finalAngular_eventual_power d 0 hy]
        exact weighted_power d y) d le_rfl, (fun d y ↦ show (∫ t in Iic y, powerWeight d t) = powerWeight d y / (1 - d.h) by
        unfold powerWeight
        rw [integral_const_mul, integral_exp_mul_Iic d.one_sub_h_pos]
        ring), sub_self]

end ResetWitness

noncomputable def radialH (d : TailData) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  sqrt (2 * X) * correctedAngular d c (log X, eta)

noncomputable def radialPowerH (d : TailData) (X : ℝ) : ℝ :=
  sqrt (2 * X) * (powerConstant d * X ^ (-(1 / 2 + d.h)))

theorem exponential_radial_weight y :
    exp y * sqrt (2 * exp y) = sqrt 2 * exp (3 * y / 2) := by
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_exp_half]
  rw [mul_left_comm, ← exp_add]
  congr 2
  ring

theorem radialH_comp_exp d c eta y :
    |exp y| • radialH d c eta (exp y) = sqrt 2 * correctedWeight d c eta y := by
  rw [abs_of_pos (exp_pos y), smul_eq_mul]
  unfold radialH correctedWeight
  rw [log_exp, ← mul_assoc, exponential_radial_weight]
  ring

theorem radialPowerH_comp_exp d y :
    |exp y| • radialPowerH d (exp y) = sqrt 2 * powerWeight d y := by
  rw [abs_of_pos (exp_pos y), smul_eq_mul]
  unfold radialPowerH
  rw [rpow_def_of_pos (exp_pos y), log_exp, ← mul_assoc, exponential_radial_weight]
  have he : exp (y * (-(1 / 2 + d.h))) = exp (-(1 / 2 + d.h) * y) := by congr 1; ring
  rw [he, mul_assoc, weighted_power]

theorem radial_difference_comp_exp d c eta y :
    |exp y| • (radialH d c eta (exp y) - radialPowerH d (exp y)) =
      sqrt 2 * (correctedWeight d c eta y - powerWeight d y) := by
  rw [smul_sub, radialH_comp_exp, radialPowerH_comp_exp, mul_sub]

namespace ResetWitness
open scoped Topology ContDiff

variable {d : TailData} {K : ℝ} (w : ResetWitness d K)

theorem radial_history_integrable eta {y} (hy : 0 ≤ y) :
    IntegrableOn (radialH d w.coefficients eta) (Ioc 0 (exp y)) := by
  rw [← image_exp_Iic]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iic
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn _).2
  simp_rw [radialH_comp_exp]
  exact (history_integrable w eta hy).const_mul (sqrt 2)

theorem radial_history_eq eta {y} (hy : 0 ≤ y) :
    (∫ X in Ioc 0 (exp y), radialH d w.coefficients eta X) =
      sqrt 2 * history d w.coefficients eta y := by
  rw [← image_exp_Iic,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) exp_injective.injOn]
  simp_rw [radialH_comp_exp]
  rw [integral_const_mul, ← history_eq_integral w eta hy]

/-- The eventual physical history, in the manuscript's `X` coordinate. -/
theorem radial_history_eventual eta {X} (hX : 0 < X)
    (hfar : tailEnd d ≤ log X) :
    (∫ u in Ioc 0 X, radialH d w.coefficients eta u) = X * radialH d w.coefficients eta X / (1 - d.h) := by
  have hr := radial_history_eq w eta ((tailEnd_pos d).le.trans hfar : 0 ≤ log X)
  rw [exp_log hX, history_eventual_power w eta hfar] at hr
  rw [hr]
  have hW := radialH_comp_exp d w.coefficients eta (log X)
  rw [exp_log hX, abs_of_pos hX, smul_eq_mul,
    correctedWeight_eq_release d w.coefficients eta (show d.releaseStart ≤ log X by
        have ht := tailStart_gt_release d
        dsimp [tailEnd] at hfar
        linarith)] at hW
  rw [hW]
  ring

theorem renormalized_radial_integrable eta :
    IntegrableOn (fun X => radialH d w.coefficients eta X - radialPowerH d X) (Ioi 0) := by
  rw [← range_exp, ← image_univ]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn _).2
  simp_rw [radial_difference_comp_exp]
  exact ((renormalized_log_integrable w eta).const_mul (sqrt 2)).integrableOn

/-- The exact renormalized angular moment (12), for the actual corrected field
and the actual eventual power coefficient. -/
theorem renormalized_angular_moment eta :
    (∫ X in Ioi 0, radialH d w.coefficients eta X - radialPowerH d X) = 0 := by
  rw [← range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn]
  simp_rw [radial_difference_comp_exp]
  rw [setIntegral_univ, integral_const_mul, renormalized_log_integral w eta, mul_zero]

end ResetWitness

end NavierStokes.ReleaseMoments
