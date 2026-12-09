module

public import NavierStokes.ParametricRephase
public import NavierStokes.OutgoingTail
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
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
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FunProp.Elab
open Real

@[expose] public section

/-!
# Energy of the constructed outgoing tail

The integrands in this file are the actual `OutgoingTail.finalAngular`.
The long release plateau is retained in the estimates; bounding the release
only by its terminal slope would give an incorrect uniformity claim in `h`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail

namespace NavierStokes.TailEnergyBounds
open scoped Topology ContDiff

noncomputable def energyDensity (d : TailData) (eta y : ℝ) : ℝ :=
  exp y * finalAngular d (y, eta) ^ 2

theorem energyDensity_pos d eta y :
    0 < energyDensity d eta y :=
  mul_pos (exp_pos _) (sq_pos_of_pos (finalAngular_pos d _))

theorem energyDensity_continuous d eta :
    Continuous (energyDensity d eta) :=
  continuous_exp.mul
    (((finalAngular_contDiff d).continuous.comp
      (continuous_id.prodMk continuous_const)).pow 2)

noncomputable def releasePrimitive (d : TailData) : ℝ → ℝ :=
  primitive (releaseSlope d)

theorem releaseAdjustment_eq d t :
    releaseAdjustment d t = releasePrimitive d t + d.core.lam * t := by
  unfold releaseAdjustment releasePrimitive primitive
  rw [intervalIntegral.integral_add
    ((releaseSlope_contDiff d).continuous.intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t)]
  simp [mul_comm]

theorem releasePrimitive_increment_le d {a b} (hab : a ≤ b) :
    releasePrimitive d b ≤ releasePrimitive d a - d.h * (b - a) := by
  have h := (fun {g : ℝ → ℝ} hg
      {a b c : ℝ} (hab : a ≤ b) (hc : ∀ t ∈ Icc a b, g t ≤ c) ↦ show primitive g b ≤ primitive g a + (b - a) * c by
      have hi : (∫ t in a..b, g t) ≤ ∫ _t in a..b, c := intervalIntegral.integral_mono_on hab
        (hg.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) hc
      have hA := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b)
      simp [intervalIntegral.integral_const, smul_eq_mul] at hi
      unfold primitive
      linarith) (releaseSlope_contDiff d).continuous hab
    (c := -d.h) (fun t _ => (releaseSlope_bounds d t).2)
  change primitive (releaseSlope d) b ≤ primitive (releaseSlope d) a - d.h * (b - a)
  linarith

@[simp] theorem releasePrimitive_zero d : releasePrimitive d 0 = 0 := by
  simp [releasePrimitive, primitive]

theorem releasePrimitive_nonpos d {t} (ht : 0 ≤ t) :
    releasePrimitive d t ≤ 0 := by
  have h := releasePrimitive_increment_le d ht
  simp [releasePrimitive_zero, sub_zero, zero_sub] at h
  exact h.trans (neg_nonpos.2 (mul_nonneg d.h_pos.le ht))

theorem releasePrimitive_plateau_le d {t}
    (ht : 0 ≤ t) (ht' : t ≤ d.secondRampStart) :
    releasePrimitive d t ≤ 1 - t := by
  by_cases h1 : t ≤ 1
  · exact (releasePrimitive_nonpos d ht).trans (sub_nonneg.2 h1)
  · have h1' : 1 ≤ t := le_of_not_ge h1
    have hA := primitive_increment (releaseSlope_contDiff d).continuous 1 t (-1)
      (fun v hv => releaseSlope_plateau d (uIcc_of_le h1' ▸ hv).1
        ((uIcc_of_le h1' ▸ hv).2.trans ht'))
    change releasePrimitive d t = releasePrimitive d 1 + (t - 1) * (-1) at hA
    linarith [releasePrimitive_nonpos d (by norm_num : (0 : ℝ) ≤ 1)]

theorem releasePrimitive_late_le d {t}
    (ht : d.secondRampStart ≤ t) :
    releasePrimitive d t ≤ -d.longHold - d.h * (t - d.secondRampStart) := by
  have hb : 0 ≤ d.secondRampStart := by grind [TailData.secondRampStart, d.longHold_pos]
  have hp := releasePrimitive_plateau_le d hb le_rfl
  have hi := releasePrimitive_increment_le d ht
  have hb' : 1 - d.secondRampStart = -d.longHold := by simp [TailData.secondRampStart]
  rw [hb'] at hp
  linarith

theorem energyDensity_release_eq d eta {y}
    (hy : d.releaseStart ≤ y) :
    energyDensity d eta y = energyDensity d eta d.releaseStart *
      exp (2 * releasePrimitive d (y - d.releaseStart)) *
      (tailShape d (y - tailStart d) / (1 - d.rho)) ^ 2 := by
  have hA := radialAmplitude_hold d.core.dropLength_pos.le (by linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d] : d.core.holdStart ≤ d.releaseStart) hy
    (P := d.core.P) (lam := d.core.lam)
  unfold energyDensity
  rw [finalAngular_uniform d eta ((releaseStart_gt_flattenEnd d).le.trans hy : d.flattenEnd ≤ y),
    finalAngular_uniform_wait d eta (releaseStart_gt_flattenEnd d).le le_rfl,
    carrier, hA, releaseAdjustment_eq]
  have hex : exp y *
      (exp (-(1 / 2 + d.core.lam) * (y - d.releaseStart)) *
        exp (releasePrimitive d (y - d.releaseStart) +
          d.core.lam * (y - d.releaseStart))) ^ 2 =
      exp d.releaseStart * exp (2 * releasePrimitive d (y - d.releaseStart)) := by
    simp only [pow_two, ← exp_add]
    congr 1
    ring
  calc
    _ = (radialAmplitude d.core.P d.core.dropLength d.core.lam d.releaseStart / 2) ^ 2 *
      (exp y *
        (exp (-(1 / 2 + d.core.lam) * (y - d.releaseStart)) *
          exp (releasePrimitive d (y - d.releaseStart) +
            d.core.lam * (y - d.releaseStart))) ^ 2) *
        (tailShape d (y - tailStart d) / (1 - d.rho)) ^ 2 := by ring
    _ = _ := by rw [hex]; ring

theorem energyDensity_release_bound d eta {y}
    (hy : d.releaseStart ≤ y) :
    energyDensity d eta y ≤ 4 * energyDensity d eta d.releaseStart *
      (exp 2 * exp (-2 * (y - d.releaseStart)) +
        d.h ^ 8 * exp 8 * exp (-(2 * d.h) * (y - d.releaseStart))) := by
  rw [energyDensity_release_eq d eta hy]
  have hE := (energyDensity_pos d eta d.releaseStart).le
  have h1 := mul_le_mul_of_nonneg_left ((fun t ↦ show (tailShape d t / (1 - d.rho)) ^ 2 ≤ 4 by
      have hA : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
      have hlo := div_nonneg (tailShape_pos d t).le hA.le
      have hup : tailShape d t / (1 - d.rho) ≤ 2 := by
        apply (div_le_iff₀ hA).2
        linarith [(tailShape_bounds d t).2, d.rho_lt_half]
      nlinarith) (y - tailStart d))
    (mul_nonneg hE (exp_pos (2 * releasePrimitive d (y - d.releaseStart))).le)
  have h2 := mul_le_mul_of_nonneg_left
    ((fun {t : ℝ} ht ↦ show exp (2 * releasePrimitive d t) ≤
   exp 2 * exp (-2 * t) +
   d.h ^ 8 * exp 8 * exp (-(2 * d.h) * t) by
        by_cases hb : t ≤ d.secondRampStart
        · have hp := exp_le_exp.2 (show 2 * releasePrimitive d t ≤ 2 + -2 * t by
            linarith [releasePrimitive_plateau_le d ht hb])
          rw [exp_add] at hp
          exact hp.trans (le_add_of_nonneg_right (by positivity))
        · have hp := exp_le_exp.2 (show 2 * releasePrimitive d t ≤
              (-2 * d.longHold) + 2 * (d.h * d.secondRampStart) + -(2 * d.h) * t by
            linarith [releasePrimitive_late_le d (le_of_not_ge hb)])
          rw [exp_add, exp_add, (fun (d : TailData) ↦ show exp (-2 * d.longHold) = d.h ^ 8 by
              have he : exp (log d.h) = d.h := exp_log d.h_pos
              calc
                exp (-2 * d.longHold) = exp (8 * log d.h) := by
                  congr 1
                  simp [TailData.longHold, one_div, log_inv]
                  ring
                _ = (exp (log d.h)) ^ 8 := by
                  simpa using exp_nat_mul (log d.h) 8
                _ = _ := by rw [he])] at hp
          exact (hp.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(show d.h * d.secondRampStart ≤ 4 by
                  have hi := log_le_sub_one_of_pos (one_div_pos.2 d.h_pos)
                  have hi' := mul_le_mul_of_nonneg_left hi d.h_pos.le
                  have hn : d.h ≠ 0 := d.h_pos.ne'
                  have hid : d.h * (1 / d.h - 1) = 1 - d.h := by field_simp
                  rw [hid] at hi'
                  dsimp [TailData.secondRampStart, TailData.longHold]
                  linarith [d.h_pos])]) : exp (2 * (d.h * d.secondRampStart)) ≤ exp 8) (pow_nonneg d.h_pos.le 8))
              (exp_pos (-(2 * d.h) * t)).le)).trans (le_add_of_nonneg_left (by positivity))) (sub_nonneg.2 hy)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hE)
  linarith

/-! ## The improper release integral -/

theorem integrableOn_shift_exp {a} (ha : 0 < a) R :
    IntegrableOn (fun y => exp (-a * (y - R))) (Ioi R) := by
  have he : (fun y => exp (-a * (y - R))) =
      (fun y => exp (a * R) * exp (-a * y)) := by
    funext y
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) R).const_mul _

theorem integral_shift_exp {a} (ha : 0 < a) R :
    (∫ y in Ioi R, exp (-a * (y - R))) = 1 / a := by
  have he : (fun y => exp (-a * (y - R))) =
      (fun y => exp (a * R) * exp (-a * y)) := by
    funext y
    rw [← exp_add]
    congr 1
    ring
  rw [he, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha), neg_mul, exp_neg]
  field_simp

noncomputable def releaseEnvelope (d : TailData) (y : ℝ) : ℝ :=
  exp 2 * exp (-2 * (y - d.releaseStart)) +
    d.h ^ 8 * exp 8 * exp (-(2 * d.h) * (y - d.releaseStart))

theorem releaseEnvelope_integrable d :
    IntegrableOn (releaseEnvelope d) (Ioi d.releaseStart) :=
  ((integrableOn_shift_exp (by norm_num : (0 : ℝ) < 2) d.releaseStart).const_mul _).add
    ((integrableOn_shift_exp (mul_pos (by norm_num) d.h_pos) d.releaseStart).const_mul _)

noncomputable def releaseConstant : ℝ := 2 * (exp 2 + exp 8)

theorem releaseConstant_pos : 0 < releaseConstant := by
  unfold releaseConstant
  positivity

theorem energyDensity_integrable_release d eta :
    IntegrableOn (energyDensity d eta) (Ioi d.releaseStart) := by
  have hm := (releaseEnvelope_integrable d).const_mul (4 * energyDensity d eta d.releaseStart)
  refine hm.mono' (energyDensity_continuous d eta).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_eq_abs, abs_of_pos (energyDensity_pos d eta y)]
  exact energyDensity_release_bound d eta hy.le

/-! ## Flattening and the uniform wait -/

theorem finalAngular_before_release d eta {y}
    (hy : y ≤ d.releaseStart) : finalAngular d (y, eta) = flattened d (y, eta) := by
  have hn : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  simp [finalAngular, releaseAdjustment_early d (sub_nonpos.2 hy), tailShape_early d (by linarith [tailStart_gt_release d] : y - tailStart d ≤ 1), hn]

theorem core_energy_hold d eta {y}
    (hy : d.core.endpoint ≤ y) :
    exp y * angular d.core.P d.core.dropLength d.core.lam (y, eta) ^ 2 =
      energyDensity d eta d.core.endpoint * exp (-2 * d.core.lam * (y - d.core.endpoint)) := by
  have hr := radialAmplitude_hold d.core.dropLength_pos.le (coreEndpoint_ge_hold d) hy
    (P := d.core.P) (lam := d.core.lam)
  unfold energyDensity
  rw [finalAngular_before d eta le_rfl]
  simp only [angular]
  rw [hr]
  have he : exp y * exp (-(1 / 2 + d.core.lam) * (y - d.core.endpoint)) ^ 2 =
      exp d.core.endpoint * exp (-2 * d.core.lam * (y - d.core.endpoint)) := by
    simp only [pow_two, ← exp_add]
    congr 1
    ring
  calc
    _ = (radialAmplitude d.core.P d.core.dropLength d.core.lam d.core.endpoint * shape eta) ^ 2 *
      (exp y * exp (-(1 / 2 + d.core.lam) * (y - d.core.endpoint)) ^ 2) := by ring
    _ = _ := by rw [he]; ring

theorem energyDensity_prefix_le d eta (heta : eta ^ 2 ≤ 1)
    {y} (hy : d.core.endpoint ≤ y) (hy' : y ≤ d.releaseStart) :
    energyDensity d eta y ≤ energyDensity d eta d.core.endpoint := by
  have hf0 : 0 ≤ flattenFactor d (y, eta) := (exp_pos _).le
  have hf1 := (show flattenFactor d (y, eta) ≤ 1 by
      have hA : logShape eta ≤ log 2 :=
        log_le_log (by positivity) (by linarith)
      apply exp_le_one_iff.2
      exact mul_nonpos_of_nonneg_of_nonpos (sigma_nonneg _) (sub_nonpos.2 hA))
  have hf2 : flattenFactor d (y, eta) ^ 2 ≤ 1 := by
    nlinarith
  have he0 := (exp_pos (-2 * d.core.lam * (y - d.core.endpoint))).le
  have he1 : exp (-2 * d.core.lam * (y - d.core.endpoint)) ≤ 1 := by simpa [exp_le_one_iff, d.core.lam_pos, sub_nonneg]
  have hE := (energyDensity_pos d eta d.core.endpoint).le
  have hid : energyDensity d eta y = energyDensity d eta d.core.endpoint *
      exp (-2 * d.core.lam * (y - d.core.endpoint)) * flattenFactor d (y, eta) ^ 2 := by
    change exp y * finalAngular d (y, eta) ^ 2 = _
    rw [finalAngular_before_release d eta hy']
    dsimp [flattened]
    rw [mul_pow, ← mul_assoc, core_energy_hold d eta hy]
  rw [hid]
  calc
    _ ≤ energyDensity d eta d.core.endpoint * exp (-2 * d.core.lam * (y - d.core.endpoint)) := by
      nlinarith [mul_nonneg hE he0]
    _ ≤ energyDensity d eta d.core.endpoint := by nlinarith

theorem endpoint_le_releaseStart (d : TailData) : d.core.endpoint ≤ d.releaseStart := by grind [flattenEnd_gt_core, releaseStart_gt_flattenEnd]

theorem energyDensity_integrable_postPulse d eta :
    IntegrableOn (energyDensity d eta) (Ioi d.core.endpoint) := by
  rw [← Ioc_union_Ioi_eq_Ioi (endpoint_le_releaseStart d)]
  exact integrableOn_union.2
    ⟨(energyDensity_continuous d eta).integrableOn_Ioc, energyDensity_integrable_release d eta⟩

noncomputable def postPulseEnergy (d : TailData) (eta : ℝ) : ℝ :=
  ∫ y in Ioi d.core.endpoint, energyDensity d eta y

theorem postPulseEnergy_nonneg d eta : 0 ≤ postPulseEnergy d eta :=
  integral_nonneg (fun y => (energyDensity_pos d eta y).le)

theorem postPulseEnergy_split d eta {a}
    (ha : d.core.endpoint ≤ a) :
    postPulseEnergy d eta = (∫ y in d.core.endpoint..a, energyDensity d eta y) +
      ∫ y in Ioi a, energyDensity d eta y := by
  have hA : Disjoint (Ioc d.core.endpoint a) (Ioi a) := by aesop
  have hB := (energyDensity_integrable_postPulse d eta).mono_set
    (show Ioi a ⊆ Ioi d.core.endpoint from fun y hy => lt_of_le_of_lt ha hy)
  rw [postPulseEnergy, ← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union hA measurableSet_Ioi (energyDensity_continuous d eta).integrableOn_Ioc hB,
    intervalIntegral.integral_of_le ha]

theorem postPulseEnergy_le_length d eta (heta : eta ^ 2 ≤ 1) :
    postPulseEnergy d eta ≤
      (d.releaseStart - d.core.endpoint + releaseConstant) * energyDensity d eta d.core.endpoint := by
  have hle := endpoint_le_releaseStart d
  have hp := intervalIntegral.integral_mono_on (μ := volume) hle
    ((energyDensity_continuous d eta).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
    (fun y hy => energyDensity_prefix_le d eta heta hy.1 hy.2)
  simp [intervalIntegral.integral_const, smul_eq_mul] at hp
  have hr := (show (∫ y in Ioi d.releaseStart, energyDensity d eta y) ≤
   releaseConstant * energyDensity d eta d.releaseStart by
      have hm := (releaseEnvelope_integrable d).const_mul (4 * energyDensity d eta d.releaseStart)
      have h := setIntegral_mono_on (energyDensity_integrable_release d eta) hm
        measurableSet_Ioi (fun y hy => energyDensity_release_bound d eta hy.le)
      rw [integral_const_mul, (fun d ↦ show (∫ y in Ioi d.releaseStart, releaseEnvelope d y) =
            exp 2 / 2 + d.h ^ 7 * exp 8 / 2 by
          unfold releaseEnvelope
          rw [integral_add
            ((integrableOn_shift_exp (by norm_num : (0 : ℝ) < 2) d.releaseStart).const_mul _)
            ((integrableOn_shift_exp (mul_pos (by norm_num) d.h_pos) d.releaseStart).const_mul _)]
          rw [integral_const_mul, integral_const_mul,
            integral_shift_exp (by norm_num : (0 : ℝ) < 2),
            integral_shift_exp (mul_pos (by norm_num) d.h_pos)]
          field_simp [d.h_pos.ne'])] at h
      have hp : d.h ^ 7 ≤ 1 := pow_le_one₀ d.h_pos.le (by linarith [d.h_lt_half])
      have hE := (energyDensity_pos d eta d.releaseStart).le
      have he := (exp_pos (8 : ℝ)).le
      have hp' := mul_le_mul_of_nonneg_right hp he
      have hA := mul_le_mul_of_nonneg_left hp' hE
      dsimp [releaseConstant]
      linarith)
  have hR := mul_le_mul_of_nonneg_left (energyDensity_prefix_le d eta heta hle le_rfl)
    releaseConstant_pos.le
  rw [postPulseEnergy_split d eta hle]
  linarith

noncomputable def tailConstant : ℝ := flattenLength + 30 + releaseConstant

theorem tailConstant_pos : 0 < tailConstant := by
  unfold tailConstant
  linarith [flattenLength_pos, releaseConstant_pos]

/-! ## Genuine parameter regularity and derivative bounds -/

theorem energyDensity_contDiff d :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => energyDensity d p.1 p.2) :=
  contDiff_snd.exp.mul
    (((finalAngular_contDiff d).comp (contDiff_snd.prodMk contDiff_fst)).pow 2)

theorem postPulseEnergy_split_flattenEnd d eta :
    postPulseEnergy d eta =
      (∫ y in d.core.endpoint..d.flattenEnd, energyDensity d eta y) +
        ∫ y in Ioi d.flattenEnd, energyDensity d 0 y := by
  rw [postPulseEnergy_split d eta (flattenEnd_gt_core d).le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold energyDensity
  rw [finalAngular_eta_independent d eta 0 hy.le]

theorem postPulseEnergy_contDiff d : ContDiff ℝ ∞ (postPulseEnergy d) := by
  have hi := ParametricRephase.intervalIntegral_contDiffOn_of_joint
    (fun p => energyDensity d p.1 p.2) univ isOpen_univ
    (energyDensity_contDiff d).contDiffOn d.core.endpoint d.flattenEnd (flattenEnd_gt_core d).le
  rw [(funext (postPulseEnergy_split_flattenEnd d) : postPulseEnergy d = (fun eta => (∫ y in d.core.endpoint..d.flattenEnd, energyDensity d eta y) + ∫ y in Ioi d.flattenEnd, energyDensity d 0 y))]
  exact (contDiffOn_univ.1 hi : ContDiff ℝ ∞ (∫ y in d.core.endpoint..d.flattenEnd, energyDensity d · y)).add contDiff_const

noncomputable def etaCoefficient (d : TailData) (eta y : ℝ) : ℝ :=
  -(4 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * eta / (1 + eta ^ 2))

theorem finalAngular_hasDerivAt_eta d eta y :
    HasDerivAt (fun q => finalAngular d (y, q))
      (-(2 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * eta / (1 + eta ^ 2)) *
        finalAngular d (y, eta)) eta := by
  have hq : HasDerivAt (fun q => 1 + q ^ 2) (2 * eta) eta := by
    simpa using ((hasDerivAt_id eta).pow 2).const_add 1
  have hn : 1 + eta ^ 2 ≠ 0 := by positivity
  have hA : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  have hs := hq.inv hn
  have hl := ((hq.log hn).sub_const (log 2)).const_mul
    (sigma ((y - d.core.endpoint) / flattenLength))
  have hf := ((hs.const_mul (radialAmplitude d.core.P d.core.dropLength d.core.lam y)).mul hl.exp)
  have hE := (hf.mul_const (exp (releaseAdjustment d (y - d.releaseStart)))).mul_const
    (tailShape d (y - tailStart d) / (1 - d.rho))
  convert! hE using 1
  dsimp [finalAngular, flattened, angular, shape, flattenFactor, logShape]
  field_simp [hn, hA] ; ring

theorem etaCoefficient_abs_le d eta y : |etaCoefficient d eta y| ≤ 2 := by
  have hs0 := sigma_nonneg ((y - d.core.endpoint) / flattenLength)
  have hs1 := sigma_le_one ((y - d.core.endpoint) / flattenLength)
  have hp : 0 < 1 + eta ^ 2 := by positivity
  have hB : 2 * |eta| ≤ 1 + eta ^ 2 := by
    linarith [sq_nonneg (|eta| - 1), sq_abs eta]
  have hA : 4 * (1 - sigma ((y - d.core.endpoint) / flattenLength)) * |eta| ≤
      4 * |eta| := by
        nlinarith [abs_nonneg eta]
  dsimp [etaCoefficient]
  rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (sub_nonneg.2 hs1), abs_of_pos hp]
  exact (div_le_iff₀ hp).2 (by linarith)

theorem energyDensity_eta_bound d eta y :
    |etaCoefficient d eta y * energyDensity d eta y| ≤ 2 * energyDensity d eta y := by
  rw [abs_mul, abs_of_pos (energyDensity_pos d eta y)]
  exact mul_le_mul_of_nonneg_right (etaCoefficient_abs_le d eta y) (energyDensity_pos d eta y).le

theorem postPulseEnergy_hasDerivAt d eta :
    HasDerivAt (postPulseEnergy d)
      (∫ y in d.core.endpoint..d.flattenEnd,
        etaCoefficient d eta y * energyDensity d eta y) eta := by
  rw [(funext (postPulseEnergy_split_flattenEnd d) : postPulseEnergy d = (fun q => (∫ y in d.core.endpoint..d.flattenEnd, energyDensity d q y) + ∫ y in Ioi d.flattenEnd, energyDensity d 0 y))]
  exact ((fun (a b : ℝ) ↦ show HasDerivAt (∫ y in a..b, energyDensity d · y)
   (∫ y in a..b, etaCoefficient d eta y * energyDensity d eta y) eta by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall eta 1).prod
        (isCompact_uIcc : IsCompact (uIcc a b))).exists_bound_of_continuousOn (show Continuous (fun p =>
          etaCoefficient d p.1 p.2 * energyDensity d p.1 p.2) by
            apply Continuous.mul _ (energyDensity_contDiff d).continuous
            unfold etaCoefficient
            have hs : Continuous (fun p : ℝ × ℝ => sigma ((p.2 - d.core.endpoint) / flattenLength)) :=
              sigma_contDiff.continuous.comp ((continuous_snd.sub continuous_const).div_const _)
            exact (((continuous_const.mul (continuous_const.sub hs)).mul continuous_fst).div
              (continuous_const.fun_add (continuous_fst.fun_pow 2)) (fun p => by positivity)).neg).continuousOn
      exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (F := energyDensity d)
        (F' := fun q y => etaCoefficient d q y * energyDensity d q y)
        (bound := fun _ => C) (Metric.ball_mem_nhds eta (by norm_num : (0 : ℝ) < 1))
        (Eventually.of_forall fun q => (energyDensity_continuous d q).aestronglyMeasurable)
        ((energyDensity_continuous d eta).intervalIntegrable a b)
        (((show Continuous (etaCoefficient d eta) by
            have hs := sigma_contDiff.continuous
            unfold etaCoefficient
            fun_prop)).mul (energyDensity_continuous d eta)).aestronglyMeasurable
        (Eventually.of_forall fun t ht q hq =>
          hC (q, t) ⟨Metric.mem_closedBall.2 (Metric.mem_ball.1 hq).le, uIoc_subset_uIcc ht⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun t _ q _ => (fun (eta y : ℝ) ↦ show HasDerivAt (energyDensity d · y)
       (etaCoefficient d eta y * energyDensity d eta y) eta by
            convert! ((finalAngular_hasDerivAt_eta d eta y).pow 2).const_mul (exp y) using 1
            dsimp [etaCoefficient, energyDensity]
            ring) q t)).2) d.core.endpoint d.flattenEnd).add_const _

/-- Parameter variation occurs only on the fixed flattening interval. -/
theorem abs_deriv_postPulseEnergy_le d eta (heta : eta ^ 2 ≤ 1) :
    |deriv (postPulseEnergy d) eta| ≤
      2 * flattenLength * energyDensity d eta d.core.endpoint := by
  rw [(postPulseEnergy_hasDerivAt d eta).deriv]
  have hA : ∀ y ∈ uIoc d.core.endpoint d.flattenEnd,
      ‖etaCoefficient d eta y * energyDensity d eta y‖ ≤
        2 * energyDensity d eta d.core.endpoint := by
    intro y hy
    have hy' := uIoc_of_le (flattenEnd_gt_core d).le ▸ hy
    have hE := energyDensity_prefix_le d eta heta hy'.1.le
      (hy'.2.trans (releaseStart_gt_flattenEnd d).le)
    simpa [norm_eq_abs] using (energyDensity_eta_bound d eta y).trans
      (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 2))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hA
  rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (flattenEnd_gt_core d).le)] at h
  have hB : d.flattenEnd - d.core.endpoint = flattenLength := by
    dsimp [TailData.flattenEnd]
    ring
  rw [hB] at h
  linarith

/-! ## Relation to the pulse normalization -/

theorem energyDensity_endpoint_le d eta :
    energyDensity d eta d.core.endpoint ≤
      exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 := by
  rw [(fun d eta ↦ show energyDensity d eta d.core.endpoint =
        (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) * exp (-26) by
      have hy : d.core.pulseStart ≤ d.core.endpoint := by
        dsimp [Parameters.endpoint]
        linarith [d.core.pulseLength_pos]
      unfold energyDensity
      rw [finalAngular_before d eta le_rfl, angular_pulse d.core eta hy]
      have he : exp d.core.endpoint *
          exp (-(1 / 2 + d.core.lam) * (d.core.endpoint - d.core.pulseStart)) ^ 2 =
          exp d.core.pulseStart * exp (-26) := by
        simp only [pow_two, ← exp_add]
        congr 1
        dsimp [Parameters.endpoint, Parameters.pulseLength]
        field_simp [d.core.lam_pos.ne'] ; ring
      calc
        _ = (pulseAmplitude d.core ^ 2 * shape eta ^ 2) *
          (exp d.core.endpoint *
            exp (-(1 / 2 + d.core.lam) * (d.core.endpoint - d.core.pulseStart)) ^ 2) := by ring
        _ = _ := by rw [he]; ring)]
  have he : exp (-26 : ℝ) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  have hp : 0 ≤ exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 := by
    positivity
  nlinarith

theorem normalized_postPulseEnergy_le d eta (heta : eta ^ 2 ≤ 1) :
    d.core.lam * postPulseEnergy d eta /
      (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) ≤
      tailConstant * d.core.lam * (1 + log (1 / d.core.lam)) := by
  have hB : 0 < exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 :=
    mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core)))
      (sq_pos_of_pos (shape_pos eta))
  apply (div_le_iff₀ hB).2
  have hA : 0 ≤ 1 + log (1 / d.core.lam) := by grind [TailData.uniformWait, d.uniformWait_pos]
  have h := mul_le_mul_of_nonneg_left (((show postPulseEnergy d eta ≤ tailConstant * (1 + log (1 / d.core.lam)) *
      energyDensity d eta d.core.endpoint by
         have hA : 0 ≤ log (1 / d.core.lam) := by grind [TailData.uniformWait, d.uniformWait_pos]
         have hc : d.releaseStart - d.core.endpoint + releaseConstant ≤
             tailConstant * (1 + log (1 / d.core.lam)) := by
           dsimp [TailData.releaseStart, TailData.flattenEnd, TailData.uniformWait, tailConstant]
           linarith [mul_nonneg (add_nonneg flattenLength_pos.le releaseConstant_pos.le) hA]
         exact (postPulseEnergy_le_length d eta heta).trans
           (mul_le_mul_of_nonneg_right hc (energyDensity_pos d eta d.core.endpoint).le))).trans
       (mul_le_mul_of_nonneg_left (energyDensity_endpoint_le d eta)
         (mul_nonneg tailConstant_pos.le hA))) d.core.lam_pos.le
  linarith

/-- Normalization of the derivative of the energy. The derivative of the
normalized quotient also has the elementary derivative of `shape eta ^ 2`. -/
theorem normalized_deriv_postPulseEnergy_le d eta (heta : eta ^ 2 ≤ 1) :
    d.core.lam * |deriv (postPulseEnergy d) eta| /
      (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) ≤
      2 * flattenLength * d.core.lam := by
  apply (div_le_iff₀ (mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core))) (sq_pos_of_pos (shape_pos eta)) : 0 < exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)).2
  have hA := (abs_deriv_postPulseEnergy_le d eta heta).trans
    (mul_le_mul_of_nonneg_left (energyDensity_endpoint_le d eta)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) flattenLength_pos.le))
  have h := mul_le_mul_of_nonneg_left hA d.core.lam_pos.le
  linarith

/-! ## Differentiating the fully normalized quotient -/

noncomputable def normalizedPostPulseEnergy (d : TailData) (eta : ℝ) : ℝ :=
  d.core.lam * postPulseEnergy d eta /
    (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)

theorem normalizedPostPulseEnergy_eq d eta :
    normalizedPostPulseEnergy d eta =
      (d.core.lam / (exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) *
        postPulseEnergy d eta * (1 + eta ^ 2) ^ 2 := by grind [normalizedPostPulseEnergy, shape]

theorem normalizedPostPulseEnergy_nonneg d eta :
    0 ≤ normalizedPostPulseEnergy d eta := by
  unfold normalizedPostPulseEnergy
  exact div_nonneg (mul_nonneg d.core.lam_pos.le (postPulseEnergy_nonneg d eta)) (by positivity)

theorem normalizedPostPulseEnergy_contDiff d :
    ContDiff ℝ ∞ (normalizedPostPulseEnergy d) := by
  rw [(funext (normalizedPostPulseEnergy_eq d) : normalizedPostPulseEnergy d = (fun eta => (d.core.lam / (exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) * postPulseEnergy d eta * (1 + eta ^ 2) ^ 2))]
  exact (contDiff_const.mul (postPulseEnergy_contDiff d)).mul
    ((contDiff_const.add (contDiff_id.pow 2)).pow 2)

theorem normalizedPostPulseEnergy_hasDerivAt d eta :
    HasDerivAt (normalizedPostPulseEnergy d)
      (d.core.lam * deriv (postPulseEnergy d) eta /
          (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2) +
        (4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta) eta := by
  have hE := ((postPulseEnergy_contDiff d).differentiable (by simp) eta).hasDerivAt
  have hp : HasDerivAt (fun q => (1 + q ^ 2) ^ 2) (4 * eta * (1 + eta ^ 2)) eta := by
    convert! (((hasDerivAt_id eta).fun_pow 2).const_add 1).fun_pow 2 using 1
    simp [id_eq]
    ring
  have hd := (hE.const_mul
    (d.core.lam / (exp d.core.pulseStart * pulseAmplitude d.core ^ 2))).fun_mul hp
  rw [(funext (normalizedPostPulseEnergy_eq d) : normalizedPostPulseEnergy d = (fun eta => (d.core.lam / (exp d.core.pulseStart * pulseAmplitude d.core ^ 2)) * postPulseEnergy d eta * (1 + eta ^ 2) ^ 2))]
  convert! hd using 1
  have hN : exp d.core.pulseStart * pulseAmplitude d.core ^ 2 ≠ 0 :=
    (mul_pos (exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core))).ne'
  simp [shape]
  field_simp [(by positivity : 1 + eta ^ 2 ≠ 0), hN]

/-- This is the derivative of the full quotient, including its shape factor. -/
theorem abs_deriv_normalizedPostPulseEnergy_le d eta
    (heta : eta ^ 2 ≤ 1) :
    |deriv (normalizedPostPulseEnergy d) eta| ≤
      (2 * flattenLength + 4 * tailConstant) * d.core.lam *
        (1 + log (1 / d.core.lam)) := by
  have hD : 0 < exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2 :=
    mul_pos (mul_pos (exp_pos _) (sq_pos_of_pos (pulseAmplitude_pos d.core)))
      (sq_pos_of_pos (shape_pos eta))
  have hp : 0 < 1 + eta ^ 2 := by positivity
  have hG : |eta| ≤ 1 := by
    apply abs_le.2
    constructor <;> linarith [sq_nonneg (eta + 1), sq_nonneg (eta - 1)]
  have hC : |4 * eta / (1 + eta ^ 2)| ≤ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    linarith [sq_nonneg eta]
  have hE0 := normalizedPostPulseEnergy_nonneg d eta
  have hE := normalized_postPulseEnergy_le d eta heta
  change normalizedPostPulseEnergy d eta ≤ _ at hE
  have hEd := normalized_deriv_postPulseEnergy_le d eta heta
  have hB :
      |d.core.lam * deriv (postPulseEnergy d) eta /
        (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)| ≤
        2 * flattenLength * d.core.lam := by
    simpa [abs_div, abs_mul, abs_of_pos d.core.lam_pos, abs_of_pos hD] using hEd
  have hA : |(4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta| ≤
      4 * (tailConstant * d.core.lam * (1 + log (1 / d.core.lam))) := by
    rw [abs_mul, abs_of_nonneg hE0]
    exact (mul_le_mul_of_nonneg_right hC hE0).trans
      (mul_le_mul_of_nonneg_left hE (by norm_num))
  have hF : 1 ≤ 1 + log (1 / d.core.lam) := by
    have := d.uniformWait_pos
    dsimp [TailData.uniformWait] at this
    linarith
  have hH := mul_le_mul_of_nonneg_left hF
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) flattenLength_pos.le) d.core.lam_pos.le)
  rw [(normalizedPostPulseEnergy_hasDerivAt d eta).deriv]
  calc
    _ ≤ |d.core.lam * deriv (postPulseEnergy d) eta /
          (exp d.core.pulseStart * pulseAmplitude d.core ^ 2 * shape eta ^ 2)| +
        |(4 * eta / (1 + eta ^ 2)) * normalizedPostPulseEnergy d eta| := abs_add_le _ _
    _ ≤ 2 * flattenLength * d.core.lam +
        4 * (tailConstant * d.core.lam * (1 + log (1 / d.core.lam))) :=
      add_le_add hB hA
    _ ≤ _ := by linarith

end NavierStokes.TailEnergyBounds
