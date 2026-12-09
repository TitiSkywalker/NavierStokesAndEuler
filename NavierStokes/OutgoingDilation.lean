module

public import NavierStokes.TerminalCompensation
public import NavierStokes.OutgoingProfile
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Conv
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
open Real

@[expose] public section

/-!
# Actual radial dilation of the constructed outgoing profile

The entrance radius rescales the radial variable. All moment laws below are
proved by change of variables in the actual integrals. The final section
locates the clean terminal switch and the second reserved compensation patch.
No heat edit is applied in this module.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open NavierStokes.OutgoingProfile NavierStokes.OutgoingTail

namespace NavierStokes.OutgoingDilation
open scoped ContDiff Topology

theorem image_mul_Ioc (R X : ℝ) (hR : 0 < R) :
    (fun x => R * x) '' Ioc 0 (X / R) = Ioc 0 X := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mul_pos hR hu.1, by simpa [mul_comm] using (le_div_iff₀ hR).1 hu.2⟩
  · intro hx
    refine ⟨x / R, ⟨div_pos hx.1 hR, (div_le_div_iff_of_pos_right hR).2 hx.2⟩, ?_⟩
    exact mul_div_cancel₀ x hR.ne'

theorem integral_dilate_Ioc (f : ℝ → ℝ) R X (hR : 0 < R) :
    (∫ x in Ioc 0 X, f (x / R)) = R * ∫ x in Ioc 0 (X / R), f x := by
  rw [← image_mul_Ioc R X hR]
  have hd : ∀ x ∈ Ioc 0 (X / R), HasDerivWithinAt (fun x => R * x) R (Ioc 0 (X / R)) x := by
    intro x _
    simpa [mul_one, id_eq] using ((hasDerivAt_id x).const_mul R).hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd
    (fun _ _ _ _ h => mul_left_cancel₀ hR.ne' h)]
  simp [abs_of_pos hR, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne', integral_const_mul]

theorem integrable_dilate_Ioc (f : ℝ → ℝ) R X (hR : 0 < R)
    (hf : IntegrableOn f (Ioc 0 (X / R))) :
    IntegrableOn (fun x => f (x / R)) (Ioc 0 X) := by
  rw [← image_mul_Ioc R X hR]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc (show ∀ x ∈ Ioc 0 (X / R), HasDerivWithinAt (fun x => R * x) R (Ioc 0 (X / R)) x by
      intro x _
      simpa [mul_one, id_eq] using ((hasDerivAt_id x).const_mul R).hasDerivWithinAt)
    (fun _ _ _ _ h => mul_left_cancel₀ hR.ne' h) _).2
  simpa [IntegrableOn, abs_of_pos hR, smul_eq_mul, mul_div_cancel_left₀ _ hR.ne'] using hf.const_mul R

theorem integral_dilate_Ioi (f : ℝ → ℝ) R X (hR : 0 < R) :
    (∫ x in Ioi X, f (x / R)) = R * ∫ x in Ioi (X / R), f x := by simp_all [div_eq_mul_inv, inv_inv, smul_eq_mul, integral_comp_mul_right_Ioi, inv_pos]

theorem integrable_dilate_Ioi_iff (f : ℝ → ℝ) R X (hR : 0 < R) :
    IntegrableOn (fun x => f (x / R)) (Ioi X) ↔ IntegrableOn f (Ioi (X / R)) := by grind [div_eq_mul_inv, integrableOn_Ioi_comp_mul_right_iff, inv_pos]

def E (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.E (p.1 / XR, p.2)
def U (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.U (p.1 / XR, p.2)
def H (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := sqrt (2 * p.1) * E F XR p
def Pi (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ := F.Pi (p.1 / XR, p.2)

def powerE (F : Profile) (XR X : ℝ) : ℝ := F.powerE (X / XR)
def powerH (F : Profile) (XR X : ℝ) : ℝ := sqrt (2 * X) * powerE F XR X

def energyDensity (F : Profile) (XR eta X : ℝ) : ℝ := U F XR (X, eta) ^ 2 - E F XR (X, eta) ^ 2 / 2
def canonicalKernel (F : Profile) (XR eta X : ℝ) : ℝ := E F XR (X, eta) ^ 2 / X

def M (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, U F XR (u, eta)
def I (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, H F XR (u, eta)
def J (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, H F XR (u, eta) * U F XR (u, eta)
def S (F : Profile) (XR eta X : ℝ) : ℝ := ∫ u in Ioc 0 X, energyDensity F XR eta u
def totalS (F : Profile) (XR eta : ℝ) : ℝ := ∫ u in Ioi 0, energyDensity F XR eta u
def renormalizedI (F : Profile) (XR eta : ℝ) : ℝ := ∫ u in Ioi 0, H F XR (u, eta) - powerH F XR u
def axisDatum (F : Profile) (XR eta : ℝ) : ℝ := -(1 / 2 : ℝ) * ∫ u in Ioi 0, canonicalKernel F XR eta u

theorem H_scaling F XR (hXR : 0 < XR) p :
    H F XR p = sqrt XR * F.H (p.1 / XR, p.2) := by
  unfold H E Profile.H
  rw [← mul_assoc, ← sqrt_mul hXR.le]
  congr 2
  field_simp

theorem powerH_scaling F XR X (hXR : 0 < XR) :
    powerH F XR X = sqrt XR * F.powerH (X / XR) := by
  unfold powerH powerE Profile.powerH
  rw [← mul_assoc, ← sqrt_mul hXR.le]
  congr 2
  field_simp

theorem canonicalKernel_scaling F XR eta X (hXR : 0 < XR) :
    canonicalKernel F XR eta X = XR⁻¹ * F.canonicalKernel eta (X / XR) := by
  unfold canonicalKernel E Profile.canonicalKernel
  by_cases hX : X = 0
  · simp [hX]
  · field_simp

theorem positive F XR p : 0 < E F XR p := F.E_pos _

theorem dilation_contDiffOn XR :
    ContDiffOn ℝ ∞ (fun p => (p.1 / XR, p.2)) domain :=
  (contDiff_fst.div_const XR).contDiffOn.prodMk contDiffOn_snd

theorem dilation_mapsTo XR (hXR : 0 < XR) :
    MapsTo (fun p => (p.1 / XR, p.2)) domain domain :=
  fun _ hp => ⟨div_pos hp.1 hXR, mem_univ _⟩

theorem E_contDiffOn F XR (hXR : 0 < XR) : ContDiffOn ℝ ∞ (E F XR) domain :=
  F.E_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

theorem U_contDiffOn F XR (hXR : 0 < XR) : ContDiffOn ℝ ∞ (U F XR) domain :=
  F.U_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

theorem Pi_contDiffOn F XR (hXR : 0 < XR) : ContDiffOn ℝ ∞ (Pi F XR) domain :=
  F.Pi_contDiffOn.comp (dilation_contDiffOn XR) (dilation_mapsTo XR hXR)

theorem mass_integrable F XR eta (hXR : 0 < XR) :
    IntegrableOn (fun X => U F XR (X, eta)) (Ioi 0) := by
  apply (integrable_dilate_Ioi_iff (fun X => F.U (X, eta)) XR 0 hXR).2
  simpa [zero_div] using F.mass_integrable eta

theorem angular_integrable F XR eta (hXR : 0 < XR) :
    IntegrableOn (fun X => H F XR (X, eta) * U F XR (X, eta)) (Ioi 0) := by
  simpa [IntegrableOn, H_scaling F XR hXR, U, mul_assoc] using ((integrable_dilate_Ioi_iff (fun X => F.H (X, eta) * F.U (X, eta)) XR 0 hXR).2
      (by simpa [zero_div] using F.angular_integrable eta)).const_mul (sqrt XR)

theorem energy_integrable F XR eta (hXR : 0 < XR) :
    IntegrableOn (energyDensity F XR eta) (Ioi 0) := by
  apply (integrable_dilate_Ioi_iff (F.energyDensity eta) XR 0 hXR).2
  simpa [zero_div] using F.energy_integrable eta

theorem renormalized_integrable F XR eta (hXR : 0 < XR) :
    IntegrableOn (fun X => H F XR (X, eta) - powerH F XR X) (Ioi 0) := by
  simpa [IntegrableOn, H_scaling F XR hXR, powerH_scaling F XR _ hXR, mul_sub] using ((integrable_dilate_Ioi_iff (fun X => F.H (X, eta) - F.powerH X) XR 0 hXR).2
      (by simpa [zero_div] using F.renormalized_integrable eta)).const_mul (sqrt XR)

theorem I_integrable F XR eta X (hXR : 0 < XR) (hX : 0 < X) :
    IntegrableOn (fun u => H F XR (u, eta)) (Ioc 0 X) := by
  simpa [IntegrableOn, H_scaling F XR hXR] using (integrable_dilate_Ioc (fun u => F.H (u, eta)) XR X hXR
      ((fun X hX ↦ show IntegrableOn (fun u => F.H (u, eta)) (Ioc 0 X) by
          apply (ReleaseMoments.ResetWitness.radial_history_integrable F.reset eta
              (le_max_left (0 : ℝ) (log X))).mono_set
          intro u hu
          refine ⟨hu.1, hu.2.trans ?_⟩
          conv_lhs => rw [← exp_log hX]
          exact exp_le_exp.2 (le_max_right _ _)) (X / XR) (div_pos hX hXR))).const_mul (sqrt XR)

theorem mass_total_zero F XR eta (hXR : 0 < XR) :
    (∫ X in Ioi 0, U F XR (X, eta)) = 0 := by
  change (∫ X in Ioi 0, F.U (X / XR, eta)) = 0
  rw [integral_dilate_Ioi (fun X => F.U (X, eta)) XR 0 hXR, zero_div, F.mass_integral_zero, mul_zero]

theorem angular_total_zero F XR eta (hXR : 0 < XR) :
    (∫ X in Ioi 0, H F XR (X, eta) * U F XR (X, eta)) = 0 := by
  simp_rw [H_scaling F XR hXR, U, mul_assoc]
  rw [integral_const_mul, integral_dilate_Ioi (fun X => F.H (X, eta) * F.U (X, eta)) XR 0 hXR,
    zero_div, F.angular_integral_zero, mul_zero, mul_zero]

theorem renormalized_zero F XR eta (hXR : 0 < XR) : renormalizedI F XR eta = 0 := by
  rw [(show renormalizedI F XR eta = (XR * sqrt XR) *
   ∫ u in Ioi 0, F.H (u, eta) - F.powerH u by
      unfold renormalizedI
      simp_rw [H_scaling F XR hXR, powerH_scaling F XR _ hXR, ← mul_sub]
      rw [integral_const_mul, integral_dilate_Ioi (fun u => F.H (u, eta) - F.powerH u) XR 0 hXR, zero_div]
      ring), F.renormalized_angular_moment, mul_zero]

theorem energy_zero {F} {C} (hF : Specification F C)
    XR eta (hXR : 0 < XR) (heta : eta ^ 2 ≤ 1) : totalS F XR eta = 0 := by
  rw [(show totalS F XR eta = XR * F.totalS eta by
      have energyDensity_scaling (F : Profile) (XR eta X : ℝ) :
          energyDensity F XR eta X = F.energyDensity eta (X / XR) := rfl
      simpa [totalS, energyDensity_scaling, zero_div, Profile.totalS] using
        integral_dilate_Ioi (F.energyDensity eta) XR 0 hXR), hF.energy_zero eta heta, mul_zero]

theorem canonicalKernel_integral F XR eta X (hXR : 0 < XR) :
    (∫ u in Ioi X, canonicalKernel F XR eta u) = ∫ u in Ioi (X / XR), F.canonicalKernel eta u := by
  simp_rw [canonicalKernel_scaling F XR eta _ hXR]
  rw [integral_const_mul, integral_dilate_Ioi (F.canonicalKernel eta) XR X hXR]
  field_simp

theorem canonicalKernel_integrable F XR eta (hXR : 0 < XR) :
    IntegrableOn (canonicalKernel F XR eta) (Ioi 0) := by
  rw [(funext (canonicalKernel_scaling F XR eta · hXR) : canonicalKernel F XR eta = fun X => XR⁻¹ * F.canonicalKernel eta (X / XR))]
  exact ((integrable_dilate_Ioi_iff (F.canonicalKernel eta) XR 0 hXR).2
      (by simpa [zero_div] using F.canonicalKernel_integrable eta)).const_mul XR⁻¹

theorem Pi_canonical F XR eta X (hXR : 0 < XR) (hX : 0 < X) :
    Pi F XR (X, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, E F XR (u, eta) ^ 2 / u := by
  change F.Pi (X / XR, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, canonicalKernel F XR eta u
  rw [canonicalKernel_integral F XR eta X hXR, F.Pi_canonical eta (div_pos hX hXR)]
  rfl

theorem axisDatum_unchanged F XR (hXR : 0 < XR) : axisDatum F XR = F.axisDatum := by
  funext eta
  rw [axisDatum, canonicalKernel_integral F XR eta 0 hXR, zero_div, ← (fun (F : Profile) eta ↦ show F.axisDatum eta = -(1 / 2 : ℝ) * ∫ u in Ioi 0, F.canonicalKernel eta u by
      rw [← range_exp, ← image_univ,
        integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
          (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn]
      simp_rw [F.canonicalKernel_comp_exp]
      rw [setIntegral_univ]
      rfl)]

def clock (XR X : ℝ) : ℝ := log (X / XR)
def radius (XR y : ℝ) : ℝ := XR * exp y

theorem radius_pos XR y (hXR : 0 < XR) : 0 < radius XR y := mul_pos hXR (exp_pos y)

theorem clock_radius XR y (hXR : 0 < XR) : clock XR (radius XR y) = y := by
  simp [clock, radius, mul_div_cancel_left₀ _ hXR.ne', log_exp]

theorem clock_center XR X y (hXR : 0 < XR) (hX : 0 < X) :
    y + log (X / radius XR y) = clock XR X := by
  rw [clock, radius, log_div hX.ne' (mul_pos hXR (exp_pos y)).ne',
    log_mul hXR.ne' (exp_pos y).ne', log_exp, log_div hX.ne' hXR.ne']
  ring

theorem clock_radius_mul XR y x (hXR : 0 < XR) (hx : 0 < x) :
    clock XR (radius XR y * x) = y + log x := by grind [mul_div_cancel_left₀ _ (radius_pos XR y hXR).ne', clock_center, mul_pos, radius_pos, mul_div_cancel_left₀]

theorem radius_le_iff XR X y (hXR : 0 < XR) (hX : 0 < X) :
    radius XR y ≤ X ↔ y ≤ clock XR X := by
  rw [clock, le_log_iff_exp_le (div_pos hX hXR), le_div_iff₀ hXR]
  simp [radius, mul_comm]

theorem radius_lt_iff XR X y (hXR : 0 < XR) (hX : 0 < X) :
    radius XR y < X ↔ y < clock XR X := by
  rw [clock, lt_log_iff_exp_lt (div_pos hX hXR), lt_div_iff₀ hXR]
  simp [radius, mul_comm]

def pulseEndRadius (F : Profile) (XR : ℝ) : ℝ := radius XR F.data.core.endpoint
def tailRadius (F : Profile) (XR : ℝ) : ℝ := radius XR (tailEnd F.data)
def switchRadius (F : Profile) (XR : ℝ) : ℝ := radius XR (HeatTailEdit.switchStart F.data)
def carrierAmplitude (F : Profile) : ℝ := HeatTailEdit.outgoingAmplitude F.data

theorem switchRadius_eq F XR :
    switchRadius F XR = XR * exp (tailStart F.data + 1 / 5) := rfl

theorem switchRadius_pos F XR (hXR : 0 < XR) : 0 < switchRadius F XR :=
  radius_pos XR _ hXR

theorem after_pulse F XR eta X (hXR : 0 < XR) (hX : 0 < X)
    (hfar : pulseEndRadius F XR ≤ X) :
    U F XR (X, eta) = 0 ∧ M F XR eta X = 0 ∧ J F XR eta X = 0 := by
  have hy := (radius_le_iff XR X F.data.core.endpoint hXR hX).1 hfar
  obtain ⟨hm, hj⟩ := F.moments_after eta (div_pos hX hXR) hy
  have M_scaling :
   M F XR eta X = XR * F.M eta (X / XR) := integral_dilate_Ioc (fun u => F.U (u, eta)) XR X hXR
  exact ⟨F.U_after eta hy, by rw [M_scaling, hm, mul_zero],
    by rw [(show J F XR eta X = (XR * sqrt XR) * F.J eta (X / XR) by
        unfold J Profile.J
        simp_rw [H_scaling F XR hXR, U, mul_assoc]
        rw [integral_const_mul, integral_dilate_Ioc (fun u => F.H (u, eta) * F.U (u, eta)) XR X hXR]
        ring), hj, mul_zero]⟩

theorem powerE_coefficient F XR X (hXR : 0 < XR) (hX : 0 < X) :
    powerE F XR X = (powerConstant F.data * XR ^ (1 / 2 + F.data.h)) * X ^ (-(1 / 2 + F.data.h)) := by
  rw [powerE, Profile.powerE, div_rpow hX.le hXR.le, rpow_neg hXR.le, div_inv_eq_mul]
  ring

theorem E_eq_clean_switch_profile F XR eta X (hXR : 0 < XR)
    (hX : switchRadius F XR ≤ X) :
    E F XR (X, eta) = HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta X := by
  have hp : 0 < X := (switchRadius_pos F XR hXR).trans_le hX
  have hy := (radius_le_iff XR X (HeatTailEdit.switchStart F.data) hXR hp).1 hX
  change UniformAngularReset.correctedAngular F.data F.reset.coefficients (clock XR X, eta) =
    finalAngular F.data (HeatTailEdit.switchStart F.data + log (X / switchRadius F XR), eta)
  rw [UniformAngularReset.correctedAngular_unchanged F.data F.reset.coefficients eta (show clock XR X ∉ Ioo (F.data.releaseStart - 4) F.data.releaseStart by
      intro h
      exact (not_lt_of_ge (show F.data.releaseStart ≤ clock XR X by
          have ht := tailStart_gt_release F.data
          dsimp [HeatTailEdit.switchStart] at hy
          linarith)) h.2)]
  rw [switchRadius, clock_center XR X (HeatTailEdit.switchStart F.data) hXR hp]

/-! ## The actual second reserved shaped-wait patch -/

def patchClock (F : Profile) : ℝ := F.data.core.pulseStart - 20
def patchRadius (F : Profile) (XR : ℝ) : ℝ := radius XR (patchClock F)
def patchRatio (F : Profile) : ℝ := exp (patchClock F - HeatTailEdit.switchStart F.data)
def patchAmplitude (F : Profile) : ℝ :=
  OutgoingSchedule.radialAmplitude F.data.core.P F.data.core.dropLength F.data.core.lam (patchClock F)
def shapedPatchAmplitude (F : Profile) (eta : ℝ) : ℝ := patchAmplitude F * OutgoingSchedule.shape eta

/-- In the coordinate `x = X / patchRadius`, the second reserved patch is
the fixed interval `(1, exp 5)`. -/
def compensationPatch : TerminalCompensation.Patch where
  left := 1
  right := exp 5
  left_pos := by norm_num
  ordered := by simpa [exp_zero] using exp_lt_exp.2 (show (0 : ℝ) < 5 by norm_num)

theorem patchClock_after_hold F : F.data.core.holdStart < patchClock F := by grind [patchClock, OutgoingSchedule.Parameters.pulseStart, F.data.core.wait_gt]

theorem patchClock_end_before_pulse F : patchClock F + 5 < F.data.core.pulseStart := by
  dsimp [patchClock]
  linarith

theorem patchRadius_pos F XR (hXR : 0 < XR) : 0 < patchRadius F XR :=
  radius_pos XR _ hXR

theorem shapedPatchAmplitude_pos F eta : 0 < shapedPatchAmplitude F eta := mul_pos ((mul_pos F.data.core.P_pos (exp_pos _) : 0 < patchAmplitude F)) (OutgoingSchedule.shape_pos eta)

theorem shapedPatchAmplitude_contDiff F : ContDiff ℝ ∞ (shapedPatchAmplitude F) :=
  contDiff_const.mul OutgoingSchedule.shape_contDiff

theorem patchRatio_pos F : 0 < patchRatio F := exp_pos _

theorem patchRadius_eq_ratio F XR :
    patchRadius F XR = patchRatio F * switchRadius F XR := by
  dsimp [patchRadius, patchRatio, switchRadius, radius]
  calc
    _ = XR * (exp (patchClock F - HeatTailEdit.switchStart F.data) *
        exp (HeatTailEdit.switchStart F.data)) := by
      rw [← exp_add]
      congr 2
      ring
    _ = _ := by ring

theorem patch_before_switch F XR (hXR : 0 < XR) :
    patchRadius F XR * compensationPatch.right < switchRadius F XR := by
  calc
    _ = (patchRatio F * compensationPatch.right) * switchRadius F XR := by
      rw [patchRadius_eq_ratio]
      ring
    _ < _ := by simpa [one_mul] using
      mul_lt_mul_of_pos_right ((show patchRatio F * compensationPatch.right < 1 by
          change exp (patchClock F - HeatTailEdit.switchStart F.data) * exp 5 < 1
          rw [← exp_add, exp_lt_one_iff]
          linarith [(show patchClock F + 5 < HeatTailEdit.switchStart F.data by
              have hp : F.data.core.pulseStart < F.data.core.endpoint := by simp [OutgoingSchedule.Parameters.endpoint, F.data.core.pulseLength_pos]
              have hf := flattenEnd_gt_core F.data
              have hr := releaseStart_gt_flattenEnd F.data
              have ht := tailStart_gt_release F.data
              have hh := patchClock_end_before_pulse F
              dsimp [HeatTailEdit.switchStart]
              linarith)])) (switchRadius_pos F XR hXR)

theorem patch_log_bounds {x} (hx : x ∈ Icc compensationPatch.left compensationPatch.right) :
    0 < x ∧ 0 ≤ log x ∧ log x ≤ 5 := by
  have hp : 0 < x := compensationPatch.left_pos.trans_le hx.1
  exact ⟨hp, log_nonneg hx.1, (log_le_iff_le_exp hp).2 hx.2⟩

theorem E_on_patch F XR eta x (hXR : 0 < XR)
    (hx : x ∈ Icc compensationPatch.left compensationPatch.right) :
    E F XR (patchRadius F XR * x, eta) =
      shapedPatchAmplitude F eta * x ^ (-(1 / 2 + F.data.core.lam)) := by
  obtain ⟨hp, hlo, hhi⟩ := patch_log_bounds hx
  change F.logE (clock XR (patchRadius F XR * x), eta) = _
  rw [patchRadius, clock_radius_mul XR (patchClock F) x hXR hp, F.logE_before eta (show patchClock F + log x ≤ F.data.core.endpoint by
      have hb := patchClock_end_before_pulse F
      dsimp [OutgoingSchedule.Parameters.endpoint]
      linarith [F.data.core.pulseLength_pos]),
    OutgoingSchedule.angular]
  rw [OutgoingSchedule.radialAmplitude_hold (P := F.data.core.P) F.data.core.dropLength_pos.le
    (show F.data.core.dropLength + 2 ≤ patchClock F from (patchClock_after_hold F).le)
    (show patchClock F ≤ patchClock F + log x by linarith)]
  rw [(show patchClock F + log x - patchClock F = log x by ring), rpow_def_of_pos hp]
  rw [(show exp (-(1 / 2 + F.data.core.lam) * log x) =
      exp (log x * -(1 / 2 + F.data.core.lam)) by congr 1; ring)]
  unfold shapedPatchAmplitude patchAmplitude
  ring

theorem patch_model F XR eta X (hXR : 0 < XR)
    (hX : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right) :
    E F XR (X, eta) = TerminalCompensation.cleanProfile F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) X := by
  have he := E_on_patch F XR eta (X / patchRadius F XR) hXR hX
  rw [mul_div_cancel₀ X (patchRadius_pos F XR hXR).ne'] at he
  rw [he]
  unfold TerminalCompensation.cleanProfile TerminalCompensation.baseProfile TerminalCompensation.slope
  congr 2
  ring

theorem correction_zero_after_switch F XR X (hXR : 0 < XR)
    c (hX : switchRadius F XR ≤ X) :
    TerminalCompensation.correction compensationPatch c (X / patchRadius F XR) = 0 := by
  by_contra hn
  exact (not_lt_of_ge hX) ((show X ≤ patchRadius F XR * compensationPatch.right by simpa [mul_comm] using (div_le_iff₀ (patchRadius_pos F XR hXR)).1 (TerminalCompensation.correction_support compensationPatch c hn).2).trans_lt (patch_before_switch F XR hXR))

/-- Any additive correction on this actual patch leaves `E*U` pointwise
unchanged, before solving its three compensation moments. -/
theorem correction_times_U_zero F XR eta X (hXR : 0 < XR)
    c :
    TerminalCompensation.correction compensationPatch c (X / patchRadius F XR) * U F XR (X, eta) = 0 := by
  by_cases hn : TerminalCompensation.correction compensationPatch c (X / patchRadius F XR) = 0
  · rw [hn, zero_mul]
  · have hs := TerminalCompensation.correction_support compensationPatch c hn
    have hu := (fun x 
   hx ↦ show U F XR (patchRadius F XR * x, eta) = 0 by
        obtain ⟨hp, hlo, hhi⟩ := patch_log_bounds hx
        change OutgoingSchedule.axial F.data.core F.amp (clock XR (patchRadius F XR * x), eta) = 0
        rw [patchRadius, clock_radius_mul XR (patchClock F) x hXR hp]
        apply OutgoingSchedule.axial_shaped_wait
        · linarith [patchClock_after_hold F]
        · linarith [patchClock_end_before_pulse F]) (X / patchRadius F XR) hs
    rw [mul_div_cancel₀ X (patchRadius_pos F XR hXR).ne'] at hu
    rw [hu, mul_zero]

/-- A specification for actual fields in the unnormalized radial variable. -/
structure DilatedSpecification (F : Profile) (XR : ℝ) : Prop where
  angular_smooth : ContDiffOn ℝ ∞ (E F XR) domain
  axial_smooth : ContDiffOn ℝ ∞ (U F XR) domain
  momentum_smooth : ContDiffOn ℝ ∞ (H F XR) domain
  pressure_smooth : ContDiffOn ℝ ∞ (Pi F XR) domain
  angular_positive : ∀ p ∈ domain, 0 < E F XR p
  mass_integrable : ∀ eta, IntegrableOn (fun X => U F XR (X, eta)) (Ioi 0)
  angular_integrable : ∀ eta, IntegrableOn (fun X => H F XR (X, eta) * U F XR (X, eta)) (Ioi 0)
  mass_zero : ∀ eta, (∫ X in Ioi 0, U F XR (X, eta)) = 0
  angular_zero : ∀ eta, (∫ X in Ioi 0, H F XR (X, eta) * U F XR (X, eta)) = 0
  after_pulse : ∀ eta X, 0 < X → pulseEndRadius F XR ≤ X →
    U F XR (X, eta) = 0 ∧ M F XR eta X = 0 ∧ J F XR eta X = 0
  energy_integrable : ∀ eta, IntegrableOn (energyDensity F XR eta) (Ioi 0)
  energy_zero : ∀ eta, eta ^ 2 ≤ 1 → totalS F XR eta = 0
  renormalized_integrable : ∀ eta,
    IntegrableOn (fun X => H F XR (X, eta) - powerH F XR X) (Ioi 0)
  renormalized_zero : ∀ eta, renormalizedI F XR eta = 0
  eventual_power : ∀ eta X, 0 < X → tailRadius F XR ≤ X →
    U F XR (X, eta) = 0 ∧ E F XR (X, eta) = powerE F XR X ∧
      I F XR eta X = X * H F XR (X, eta) / (1 - F.data.h)
  ideal_prefix : ∀ eta X, 0 < X → X ≤ XR →
    E F XR (X, eta) = F.data.core.P * OutgoingSchedule.shape eta * (X / XR) ^ (1 / 10 : ℝ) ∧
    U F XR (X, eta) = 4 * eta ∧
    Pi F XR (X, eta) = axisDatum F XR eta +
      (5 / 2) * F.data.core.P ^ 2 * OutgoingSchedule.shape eta ^ 2 * (X / XR) ^ (1 / 5 : ℝ)
  pressure_integrable : ∀ eta, IntegrableOn (canonicalKernel F XR eta) (Ioi 0)
  pressure_canonical : ∀ eta X, 0 < X →
    Pi F XR (X, eta) = -(1 / 2 : ℝ) * ∫ u in Ioi X, E F XR (u, eta) ^ 2 / u
  axis_unchanged : axisDatum F XR = F.axisDatum
  axis_limit : ∀ eta,
    Tendsto (fun X => Pi F XR (X, eta)) (𝓝[>] (0 : ℝ)) (𝓝 (axisDatum F XR eta))
  fixed_switch_amplitude : ∀ eta,
    E F XR (switchRadius F XR, eta) = carrierAmplitude F * (1 - F.data.rho)
  shaped_patch : ∀ eta x, x ∈ Icc compensationPatch.left compensationPatch.right →
    U F XR (patchRadius F XR * x, eta) = 0 ∧
    E F XR (patchRadius F XR * x, eta) =
      shapedPatchAmplitude F eta * x ^ (-(1 / 2 + F.data.core.lam))
  patch_disjoint : Disjoint (Icc (patchRadius F XR) (patchRadius F XR * compensationPatch.right))
    (Ici (switchRadius F XR))

end NavierStokes.OutgoingDilation
