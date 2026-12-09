module

public import NavierStokes.OutgoingSchedule
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Mathlib.Analysis.Normed.Group.Bounded
open Real

@[expose] public section

/-!
# Constructed flattening, release, and terminal power tail

This file extends the actual outgoing core.  The angular/pressure-neutral
moment edit is deliberately a separate operation: its required release datum
is used to initialize an explicitly solved scalar ODE, but is not asserted
to be the unedited angular history.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule

namespace NavierStokes.OutgoingTail
open scoped Topology ContDiff

/-! ## A proved, fixed bound on the actual step derivative -/

theorem edge_derivative_nonneg x :
    0 ≤ 2 * FlatCutoff.edge 1 x / x ^ 3 := by
  by_cases hx : 0 < x
  · exact div_nonneg (mul_nonneg (by norm_num) (FlatCutoff.edge_nonneg 1 x))
      (pow_nonneg hx.le 3)
  · simp [FlatCutoff.edge_of_nonpos 1 (le_of_not_gt hx)]

theorem sigma_derivative_nonneg x : 0 ≤ deriv sigma x := by
  have ha := FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) x
  have hq := ha.div (ha.fun_add (show HasDerivAt (fun y => FlatCutoff.edge 1 (1 - y))
      (-(2 * FlatCutoff.edge 1 (1 - x) / (1 - x) ^ 3)) x by
      convert! (FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 1) (1 - x)).comp x
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) using 1 ; ring)) (sigma_denom_pos x).ne'
  change HasDerivAt sigma _ x at hq
  rw [hq.deriv]
  apply div_nonneg
  · nlinarith [mul_nonneg (edge_derivative_nonneg x) (FlatCutoff.edge_nonneg 1 (1 - x)),
      mul_nonneg (FlatCutoff.edge_nonneg 1 x) (edge_derivative_nonneg (1 - x))]
  · positivity

theorem sigma_derivative_zero_left {x} (hx : x < 0) : deriv sigma x = 0 := by
  rw [(show sigma =ᶠ[𝓝 x] (fun _ => 0) by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact sigma_zero hy.le).deriv_eq]
  simp

theorem exists_sigma_derivative_bound :
    ∃ S, 1 ≤ S ∧ ∀ x, deriv sigma x ≤ S := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (sigma_contDiff.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (le_abs_self _).trans ((hC x hx : |deriv sigma x| ≤ C).trans
      (le_max_left _ _))
  · have hx' : x < 0 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hx' with hx' | hx'
    · simp [sigma_derivative_zero_left hx', sigma_derivative_zero_left, le_max_right]
    · rw [(fun {x : ℝ} hx ↦ show deriv sigma x = 0 by
        rw [(show sigma =ᶠ[𝓝 x] (fun _ => 1) by
            filter_upwards [lt_mem_nhds hx] with y hy
            exact sigma_one hy.le).deriv_eq]
        simp) hx']
      exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)

def stepBound : ℝ := Classical.choose exists_sigma_derivative_bound

theorem stepBound_ge_one : 1 ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).1

theorem sigma_derivative_le x : deriv sigma x ≤ stepBound :=
  (Classical.choose_spec exists_sigma_derivative_bound).2 x

def flattenLength : ℝ := 10 * (stepBound + 1) * log 2 + 1

theorem flattenLength_pos : 0 < flattenLength := by
  have hA : 0 < log 2 := log_pos (by norm_num)
  unfold flattenLength
  nlinarith [stepBound_ge_one]

def tailCoefficient : ℝ := exp (-5) / (16 * (stepBound + 1))

theorem tailCoefficient_pos : 0 < tailCoefficient := by
  apply div_pos (exp_pos _)
  linarith [stepBound_ge_one]

theorem tailCoefficient_le : tailCoefficient ≤ exp (-5) / 16 := by
  unfold tailCoefficient
  apply div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
  linarith [stepBound_ge_one]

structure TailData where
  core : Parameters
  h : ℝ
  h_pos : 0 < h
  h_small : 2 * h < core.lam

namespace TailData
open scoped Topology ContDiff

theorem h_lt_half (d : TailData) : d.h < 1 / 2 := by
  linarith [d.h_small, d.core.lam_lt]

theorem h_lt_lam (d : TailData) : d.h < d.core.lam := by
  linarith [d.h_small, d.h_pos]

theorem one_sub_h_pos (d : TailData) : 0 < 1 - d.h := by
  linarith [d.h_lt_half]

def flattenEnd (d : TailData) : ℝ := d.core.endpoint + flattenLength
def uniformWait (d : TailData) : ℝ := 30 * log (1 / d.core.lam)
def releaseStart (d : TailData) : ℝ := d.flattenEnd + d.uniformWait

theorem uniformWait_pos (d : TailData) : 0 < d.uniformWait := by
  unfold uniformWait
  apply mul_pos (by norm_num)
  apply log_pos
  apply (lt_div_iff₀ d.core.lam_pos).2
  linarith [d.core.lam_lt]

def longHold (d : TailData) : ℝ := 4 * log (1 / d.h)
def secondRampStart (d : TailData) : ℝ := 1 + d.longHold
def rampEnd (d : TailData) : ℝ := d.secondRampStart + 1

theorem longHold_pos (d : TailData) : 0 < d.longHold := by
  unfold longHold
  apply mul_pos (by norm_num)
  apply log_pos
  apply (lt_div_iff₀ d.h_pos).2
  linarith [d.h_lt_half]

theorem rampEnd_pos (d : TailData) : 0 < d.rampEnd := by grind [rampEnd, secondRampStart, d.longHold_pos]

def rho (d : TailData) : ℝ := tailCoefficient * d.h

theorem rho_pos (d : TailData) : 0 < d.rho := mul_pos tailCoefficient_pos d.h_pos

theorem rho_lt_half (d : TailData) : d.rho < 1 / 2 := (show d.rho < d.h by
      unfold rho
      nlinarith [(show tailCoefficient < 1 by
          have he : Real.exp (-5 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          linarith [tailCoefficient_le]), d.h_pos]).trans d.h_lt_half

end TailData

/-! ## The fixed terminal taper and its positive weighted debt -/

def tailShape (d : TailData) (t : ℝ) : ℝ :=
  1 - d.rho + d.rho * sigma ((t - 1) / 2)

def tailShapeDeriv (d : TailData) (t : ℝ) : ℝ :=
  (d.rho / 2) * deriv sigma ((t - 1) / 2)

theorem tailShape_contDiff d : ContDiff ℝ ∞ (tailShape d) :=
  contDiff_const.add (contDiff_const.mul
    (sigma_contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)))

theorem tailShapeDeriv_contDiff d : ContDiff ℝ ∞ (tailShapeDeriv d) := contDiff_const.mul (((contDiff_infty_iff_deriv.1 sigma_contDiff).2).comp
    ((contDiff_id.sub contDiff_const).div_const 2))

theorem tailShape_hasDerivAt d t :
    HasDerivAt (tailShape d) (tailShapeDeriv d t) t := by
  convert! ((((sigma_contDiff.differentiable (by simp) ((t - 1) / 2)).hasDerivAt).comp t (((hasDerivAt_id t).sub_const 1).div_const 2)).const_mul d.rho).const_add (1 - d.rho) using 1 ; simp [tailShapeDeriv] ; ring

theorem tailShape_early d {t} (ht : t ≤ 1) :
    tailShape d t = 1 - d.rho := by grind [tailShape, sigma_zero]

theorem tailShape_late d {t} (ht : 3 ≤ t) : tailShape d t = 1 := by grind [tailShape, sigma_one]

theorem tailShape_bounds d t :
    1 - d.rho ≤ tailShape d t ∧ tailShape d t ≤ 1 := by
  have hlo := mul_nonneg d.rho_pos.le (sigma_nonneg ((t - 1) / 2))
  have hhi := mul_le_mul_of_nonneg_left (sigma_le_one ((t - 1) / 2)) d.rho_pos.le
  unfold tailShape
  constructor <;> linarith

theorem tailShape_pos d t : 0 < tailShape d t := by grind [tailShape_bounds, d.rho_lt_half]

theorem tailShapeDeriv_nonneg d t : 0 ≤ tailShapeDeriv d t :=
  mul_nonneg (div_nonneg d.rho_pos.le (by norm_num)) (sigma_derivative_nonneg _)

theorem tailShapeDeriv_integral d :
    (∫ t in (0 : ℝ)..3, tailShapeDeriv d t) = d.rho := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => tailShape_hasDerivAt d t) ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
  rw [tailShape_late d (by norm_num), tailShape_early d (by norm_num)] at h
  linarith

def tailLogSlope (d : TailData) (t : ℝ) : ℝ := -d.h + tailShapeDeriv d t / tailShape d t

def tailDebt (d : TailData) : ℝ :=
  (∫ t in (0 : ℝ)..3, exp ((1 - d.h) * t) * tailShapeDeriv d t) / (1 - d.rho)

theorem tailDebt_bounds d :
    d.rho / (1 - d.rho) ≤ tailDebt d ∧
      tailDebt d ≤ exp 3 * d.rho / (1 - d.rho) := by
  have hA : 0 < 1 - d.rho := by linarith [d.rho_lt_half]
  have hc : Continuous (fun t => exp ((1 - d.h) * t) * tailShapeDeriv d t) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (tailShapeDeriv_contDiff d).continuous
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (by norm_num) ((tailShapeDeriv_contDiff d).continuous.intervalIntegrable 0 3)
    (hc.intervalIntegrable 0 3) (fun t ht => ?_)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 3)
    (g := fun t => exp 3 * tailShapeDeriv d t)
    (by norm_num) (hc.intervalIntegrable 0 3)
    ((continuous_const.mul (tailShapeDeriv_contDiff d).continuous).intervalIntegrable 0 3)
    (fun t ht => ?_)
  · rw [tailShapeDeriv_integral] at hlo
    rw [intervalIntegral.integral_const_mul, tailShapeDeriv_integral] at hhi
    exact ⟨(div_le_div_iff_of_pos_right hA).2 hlo,
      (div_le_div_iff_of_pos_right hA).2 hhi⟩
  · have he : exp ((1 - d.h) * t) ≤ exp 3 := by
      apply exp_le_exp.2
      nlinarith [d.h_pos, ht.1, ht.2]
    exact mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t)
  · have he : 1 ≤ exp ((1 - d.h) * t) :=
      one_le_exp_iff.2 (mul_nonneg d.one_sub_h_pos.le ht.1)
    linarith [mul_le_mul_of_nonneg_right he (tailShapeDeriv_nonneg d t)]

theorem tailDebt_pos d : 0 < tailDebt d :=
  (div_pos d.rho_pos (by linarith [d.rho_lt_half])).trans_le (tailDebt_bounds d).1

theorem tail_taper_log_derivative d t :
    0 ≤ tailShapeDeriv d t / tailShape d t ∧
      tailShapeDeriv d t / tailShape d t < d.h / 4 := by
  have hS : 0 ≤ stepBound := le_trans (by norm_num) stepBound_ge_one
  have hA : tailShapeDeriv d t ≤ d.rho / 2 * stepBound :=
    mul_le_mul_of_nonneg_left (sigma_derivative_le _) (div_nonneg d.rho_pos.le (by norm_num))
  have hrS : d.rho * stepBound ≤ d.h / 16 := by
    have h := mul_le_mul_of_nonneg_right (show tailCoefficient * stepBound ≤ 1 / 16 by
        unfold tailCoefficient
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (show 0 < 16 * (stepBound + 1) by linarith)).2
        linarith [mul_le_mul_of_nonneg_right (exp_le_one_iff.2 (by norm_num) : exp (-5 : ℝ) ≤ 1) hS]) d.h_pos.le
    unfold TailData.rho
    linarith
  exact ⟨div_nonneg (tailShapeDeriv_nonneg d t) (tailShape_pos d t).le,
    (show tailShapeDeriv d t / tailShape d t ≤ d.rho * stepBound by
        apply (div_le_iff₀ (tailShape_pos d t)).2
        linarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ tailShape d t by linarith [(tailShape_bounds d t).1, d.rho_lt_half]) (mul_nonneg d.rho_pos.le hS)]).trans_lt (by linarith [d.h_pos])⟩

/-! ## Actual release coefficient and the integrating-factor solution -/

def releaseSlope (d : TailData) (t : ℝ) : ℝ :=
  -d.core.lam - (1 - d.core.lam) * sigma t +
    (1 - d.h) * sigma (t - d.secondRampStart)

theorem releaseSlope_contDiff d : ContDiff ℝ ∞ (releaseSlope d) :=
  (contDiff_const.sub (contDiff_const.mul sigma_contDiff)).add
    (contDiff_const.mul (sigma_contDiff.comp (contDiff_id.sub contDiff_const)))

theorem releaseSlope_plateau d {t} (ht : 1 ≤ t)
    (ht' : t ≤ d.secondRampStart) : releaseSlope d t = -1 := by grind [releaseSlope, sigma_one ht, sigma_one, sigma_zero]

theorem releaseSlope_late d {t} (ht : d.rampEnd ≤ t) :
    releaseSlope d t = -d.h := by grind [releaseSlope, TailData.rampEnd, TailData.secondRampStart, sigma_one, d.longHold_pos]

theorem releaseSlope_bounds d t :
    -1 ≤ releaseSlope d t ∧ releaseSlope d t ≤ -d.h := by
  have ha0 := sigma_nonneg t
  have ha1 := sigma_le_one t
  have hh : 0 ≤ 1 - d.h := d.one_sub_h_pos.le
  have hla := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 1 - d.core.lam by linarith [d.core.lam_lt])
  have hhb := mul_nonneg hh (sigma_nonneg (t - d.secondRampStart))
  have hba := mul_le_mul_of_nonneg_left (show sigma (t - d.secondRampStart) ≤ sigma t by
      apply sigma_monotone
      dsimp [TailData.secondRampStart]
      linarith [d.longHold_pos]) hh
  have hA := mul_le_mul_of_nonneg_left ha1 (sub_nonneg.2 d.h_lt_lam.le)
  unfold releaseSlope
  constructor <;> linarith

def releaseRate (d : TailData) (t : ℝ) : ℝ := 1 + releaseSlope d t
def releaseSource (d : TailData) (t : ℝ) : ℝ := -releaseSlope d t - d.h
def initialLag (d : TailData) : ℝ := (d.core.lam - d.h) / (1 - d.core.lam)

theorem initialLag_gt_h d : d.h < initialLag d := by
  apply (lt_div_iff₀ (show 0 < 1 - d.core.lam by linarith [d.core.lam_lt])).2
  linarith [d.h_small, mul_pos d.h_pos d.core.lam_pos]

theorem releaseRate_contDiff d : ContDiff ℝ ∞ (releaseRate d) :=
  contDiff_const.add (releaseSlope_contDiff d)

theorem releaseSource_contDiff d : ContDiff ℝ ∞ (releaseSource d) :=
  (releaseSlope_contDiff d).neg.sub contDiff_const

def linearLag (a b : ℝ → ℝ) (q : ℝ) (t : ℝ) : ℝ :=
  exp (-primitive a t) *
    (q + primitive (fun v => exp (primitive a v) * b v) t)

theorem linearLag_contDiff {a b} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) q : ContDiff ℝ ∞ (linearLag a b q) :=
  (primitive_contDiff ha).neg.exp.mul
    (contDiff_const.add (primitive_contDiff ((primitive_contDiff ha).exp.mul hb)))

theorem linearLag_initial a b q : linearLag a b q 0 = q := by
  simp [linearLag, primitive]

theorem linearLag_hasDerivAt {a b} (ha : Continuous a) (hb : Continuous b)
    q t : HasDerivAt (linearLag a b q) (b t - a t * linearLag a b q t) t := by
  have hc : Continuous (fun v => exp (primitive a v) * b v) :=
    (continuous_exp.comp (continuous_iff_continuousAt.2
      (fun v => (primitive_hasDerivAt ha v).continuousAt))).mul hb
  have he : exp (-primitive a t) * exp (primitive a t) = 1 := by simp [← exp_add]
  convert! (((primitive_hasDerivAt ha t).neg.exp).mul
      ((primitive_hasDerivAt hc t).const_add q)) using 1
  dsimp [linearLag]
  linarith [congrArg (fun v => v * b t) he]

def releaseLag (d : TailData) : ℝ → ℝ :=
  linearLag (releaseRate d) (releaseSource d) (initialLag d)

theorem releaseLag_initial d : releaseLag d 0 = initialLag d :=
  linearLag_initial _ _ _

theorem release_source_nonneg d t : 0 ≤ releaseSource d t := by grind [releaseSource, releaseSlope_bounds]

theorem release_rate_bounds d t :
    0 ≤ releaseRate d t ∧ releaseRate d t ≤ 1 := by grind [releaseRate, releaseSlope_bounds, d.h_pos]

theorem release_rate_integral_bound d :
    primitive (releaseRate d) d.rampEnd ≤ 2 := by
  have hc := (releaseRate_contDiff d).continuous
  have h1 : (∫ t in (0 : ℝ)..1, releaseRate d t) ≤ 1 := by
    simpa using (intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
        (g := fun _ => (1 : ℝ)) (by norm_num) (hc.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) (fun t _ => (release_rate_bounds d t).2))
  have hm : (∫ t in (1 : ℝ)..d.secondRampStart, releaseRate d t) = 0 := by
    calc
      _ = ∫ _t in (1 : ℝ)..d.secondRampStart, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' := uIcc_of_le (show 1 ≤ d.secondRampStart by
          dsimp [TailData.secondRampStart]; linarith [d.longHold_pos]) ▸ ht
        dsimp [releaseRate]
        rw [releaseSlope_plateau d ht'.1 ht'.2]
        norm_num
      _ = 0 := by simp
  have h2 : (∫ t in d.secondRampStart..d.rampEnd, releaseRate d t) ≤ 1 := by
    simpa [TailData.rampEnd] using (intervalIntegral.integral_mono_on (μ := volume) (show d.secondRampStart ≤ d.rampEnd by dsimp [TailData.rampEnd]; linarith)
        (g := fun _ => (1 : ℝ)) (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _ => (release_rate_bounds d t).2))
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 d.secondRampStart)
  have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 d.secondRampStart) (hc.intervalIntegrable d.secondRampStart d.rampEnd)
  unfold primitive
  linarith

theorem releaseLag_gt_tailDebt d : tailDebt d < releaseLag d d.rampEnd := ((show tailDebt d < Real.exp (-2) * d.h by
      exact (show tailDebt d ≤ Real.exp (-2) * d.h / 8 by
          calc
            tailDebt d ≤ Real.exp 3 * d.rho / (1 - d.rho) := (tailDebt_bounds d).2
            _ ≤ 2 * Real.exp 3 * d.rho := (show Real.exp 3 * d.rho / (1 - d.rho) ≤ 2 * Real.exp 3 * d.rho by
                apply (div_le_iff₀ (show 0 < 1 - d.rho by linarith [d.rho_lt_half])).2
                linarith [mul_nonneg (mul_nonneg (Real.exp_pos _).le d.rho_pos.le : 0 ≤ Real.exp 3 * d.rho) (show 0 ≤ 1 - 2 * d.rho by linarith [d.rho_lt_half])])
            _ ≤ 2 * Real.exp 3 * ((Real.exp (-5) / 16) * d.h) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tailCoefficient_le d.h_pos.le : d.rho ≤ (Real.exp (-5) / 16) * d.h) (by positivity)
            _ = (Real.exp 3 * Real.exp (-5)) * d.h / 8 := by ring
            _ = Real.exp (-2) * d.h / 8 := by rw [← Real.exp_add]; norm_num).trans_lt (by linarith [mul_pos (Real.exp_pos (-2)) d.h_pos]))).trans ((mul_lt_mul_of_pos_left (initialLag_gt_h d) (Real.exp_pos (-2))).trans_le ((show Real.exp (-2) * initialLag d ≤ releaseLag d d.rampEnd by
      have hsource : 0 ≤ primitive
          (fun t => Real.exp (primitive (releaseRate d) t) * releaseSource d t) d.rampEnd :=
        intervalIntegral.integral_nonneg d.rampEnd_pos.le
          (fun t _ => mul_nonneg (Real.exp_pos _).le (release_source_nonneg d t))
      unfold releaseLag linearLag
      nlinarith [mul_nonneg (Real.exp_pos (-primitive (releaseRate d) d.rampEnd)).le hsource,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [release_rate_integral_bound d]) : Real.exp (-2) ≤ Real.exp (-primitive (releaseRate d) d.rampEnd)) (d.h_pos.le.trans (initialLag_gt_h d).le : 0 ≤ initialLag d)])))

def decayHold (d : TailData) : ℝ :=
  log (releaseLag d d.rampEnd / tailDebt d) / (1 - d.h)

theorem decayHold_pos d : 0 < decayHold d := by
  apply div_pos _ d.one_sub_h_pos
  apply log_pos
  exact (one_lt_div (tailDebt_pos d)).2 (releaseLag_gt_tailDebt d)

theorem decayHold_hits_target d :
    releaseLag d d.rampEnd * exp (-(1 - d.h) * decayHold d) = tailDebt d := by
  have hq : 0 < releaseLag d d.rampEnd := (tailDebt_pos d).trans (releaseLag_gt_tailDebt d)
  rw [(show -(1 - d.h) * decayHold d = -log (releaseLag d d.rampEnd / tailDebt d) by
      unfold decayHold
      field_simp [d.one_sub_h_pos.ne']), exp_neg, exp_log (div_pos hq (tailDebt_pos d))]
  field_simp

/-! ## One globally smooth positive angular profile -/

def logShape (eta : ℝ) : ℝ := log (1 + eta ^ 2)

theorem logShape_contDiff : ContDiff ℝ ∞ logShape :=
  (contDiff_const.add (contDiff_id.pow 2)).log (fun eta => by positivity)

def flattenFactor (d : TailData) (p : ℝ × ℝ) : ℝ :=
  exp (sigma ((p.1 - d.core.endpoint) / flattenLength) * (logShape p.2 - log 2))

def flattened (d : TailData) (p : ℝ × ℝ) : ℝ :=
  angular d.core.P d.core.dropLength d.core.lam p * flattenFactor d p

theorem flattened_contDiff d : ContDiff ℝ ∞ (flattened d) := (angular_contDiff _ _ _).mul ((((sigma_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const flattenLength)).mul
      ((logShape_contDiff.comp contDiff_snd).sub contDiff_const)).exp : ContDiff ℝ ∞ (flattenFactor d)))

theorem flattened_pos d p : 0 < flattened d p :=
  mul_pos (angular_pos d.core.P_pos _ _ _) (exp_pos _)

theorem flattenFactor_before d eta {y}
    (hy : y ≤ d.core.endpoint) : flattenFactor d (y, eta) = 1 := by
  simp [flattenFactor, sigma_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) flattenLength_pos.le : (y - d.core.endpoint) / flattenLength ≤ 0)]

theorem flattened_before d eta {y}
    (hy : y ≤ d.core.endpoint) :
    flattened d (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  simp [flattened, flattenFactor_before d eta hy]

theorem flattened_uniform d eta {y}
    (hy : d.flattenEnd ≤ y) :
    flattened d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  simp [flattened, angular, flattenFactor, sigma_one (show 1 ≤ (y - d.core.endpoint) / flattenLength by
      apply (le_div_iff₀ flattenLength_pos).2
      dsimp [TailData.flattenEnd] at hy
      linarith), one_mul, logShape,
    exp_sub, exp_log (show 0 < 1 + eta ^ 2 by positivity), exp_log (by norm_num : (0 : ℝ) < 2), shape]
  field_simp

def releaseAdjustment (d : TailData) : ℝ → ℝ :=
  primitive (releaseSlope d · + d.core.lam)

theorem releaseAdjustment_early d {t} (ht : t ≤ 0) :
    releaseAdjustment d t = 0 := by
  unfold releaseAdjustment primitive
  calc
    _ = ∫ _v in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp
      rw [(fun {t : ℝ} (ht : t ≤ 0) ↦ show releaseSlope d t = -d.core.lam by
          simp [releaseSlope, sigma_zero ht, sigma_zero (show t - d.secondRampStart ≤ 0 by
              dsimp [TailData.secondRampStart]
              linarith [d.longHold_pos])]) ((uIcc_of_ge ht ▸ hv).2)]
      ring
    _ = 0 := by simp

def tailStart (d : TailData) : ℝ := d.releaseStart + d.rampEnd + decayHold d
def tailEnd (d : TailData) : ℝ := tailStart d + 3

theorem releaseStart_gt_flattenEnd (d : TailData) : d.flattenEnd < d.releaseStart := by simp [TailData.releaseStart, d.uniformWait_pos]

theorem flattenEnd_gt_core (d : TailData) : d.core.endpoint < d.flattenEnd := by simp [TailData.flattenEnd, flattenLength_pos]

theorem tailStart_gt_release d : d.releaseStart < tailStart d := by grind [tailStart, d.rampEnd_pos, decayHold_pos]

def finalAngular (d : TailData) (p : ℝ × ℝ) : ℝ :=
  flattened d p * exp (releaseAdjustment d (p.1 - d.releaseStart)) *
    (tailShape d (p.1 - tailStart d) / (1 - d.rho))

theorem finalAngular_contDiff d : ContDiff ℝ ∞ (finalAngular d) := ((flattened_contDiff d).mul (((primitive_contDiff ((releaseSlope_contDiff d).add contDiff_const) : ContDiff ℝ ∞ (releaseAdjustment d))).comp
    (contDiff_fst.sub contDiff_const)).exp).mul
    (((tailShape_contDiff d).comp (contDiff_fst.sub contDiff_const)).div_const _)

theorem finalAngular_pos d p : 0 < finalAngular d p :=
  mul_pos (mul_pos (flattened_pos d p) (exp_pos _))
    (div_pos (tailShape_pos d _) (by linarith [d.rho_lt_half]))

theorem finalAngular_before d eta {y}
    (hy : y ≤ d.core.endpoint) :
    finalAngular d (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  have hC : y - d.releaseStart ≤ 0 := by
    linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]
  have hA : y - tailStart d ≤ 1 := by linarith [tailStart_gt_release d]
  have hB : 1 - d.rho ≠ 0 := by linarith [d.rho_lt_half]
  simp [finalAngular, flattened_before d eta hy, releaseAdjustment_early d hC,
    tailShape_early d hA, hB]

def carrier (d : TailData) (y : ℝ) : ℝ :=
  (radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2) *
    exp (releaseAdjustment d (y - d.releaseStart))

theorem carrier_pos d y : 0 < carrier d y := by
  unfold carrier radialAmplitude
  exact mul_pos (div_pos (mul_pos d.core.P_pos (exp_pos _)) (by norm_num)) (exp_pos _)

theorem finalAngular_uniform d eta {y}
    (hy : d.flattenEnd ≤ y) :
    finalAngular d (y, eta) = carrier d y * (tailShape d (y - tailStart d) / (1 - d.rho)) := by
  rw [finalAngular, flattened_uniform d eta hy]
  rfl

theorem finalAngular_eta_independent d eta eta' {y}
    (hy : d.flattenEnd ≤ y) : finalAngular d (y, eta) = finalAngular d (y, eta') := by
  rw [finalAngular_uniform d eta hy, finalAngular_uniform d eta' hy]

theorem finalAngular_uniform_wait d eta {y}
    (hy : d.flattenEnd ≤ y) (hy' : y ≤ d.releaseStart) :
    finalAngular d (y, eta) = radialAmplitude d.core.P d.core.dropLength d.core.lam y / 2 := by
  rw [finalAngular_uniform d eta hy]
  simp [carrier, releaseAdjustment_early d (by linarith : y - d.releaseStart ≤ 0),
    tailShape_early d (show y - tailStart d ≤ 1 by linarith [tailStart_gt_release d]), (show 1 - d.rho ≠ 0 by linarith [d.rho_lt_half])]

theorem coreEndpoint_ge_hold (d : TailData) : d.core.holdStart ≤ d.core.endpoint := by grind [Parameters.endpoint, d.core.pulseStart_ge_hold, d.core.pulseLength_pos]

def powerConstant (d : TailData) : ℝ :=
  carrier d (tailStart d) * exp ((1 / 2 + d.h) * tailStart d) / (1 - d.rho)

theorem powerConstant_pos d : 0 < powerConstant d :=
  div_pos (mul_pos (carrier_pos d _) (exp_pos _)) (by linarith [d.rho_lt_half])

theorem finalAngular_tail d eta {y} (hy : tailStart d ≤ y) :
    finalAngular d (y, eta) =
      powerConstant d * exp (-(1 / 2 + d.h) * y) * tailShape d (y - tailStart d) := by
  rw [finalAngular_uniform d eta (show d.flattenEnd ≤ y by linarith [tailStart_gt_release d, releaseStart_gt_flattenEnd d]), (fun {a y : ℝ}
   (ha : d.releaseStart + d.rampEnd ≤ a) (hay : a ≤ y) ↦ show carrier d y = carrier d a * exp (-(1 / 2 + d.h) * (y - a)) by
      have hat : a - d.releaseStart ≤ y - d.releaseStart := by linarith
      unfold carrier
      rw [(radialAmplitude_hold d.core.dropLength_pos.le (show d.core.holdStart ≤ a by
            linarith [coreEndpoint_ge_hold d, flattenEnd_gt_core d, releaseStart_gt_flattenEnd d,
              d.rampEnd_pos]) hay
          (P := d.core.P) (lam := d.core.lam)), ((fun d {a t : ℝ}
          (ha : d.rampEnd ≤ a) (hat : a ≤ t) ↦ show releaseAdjustment d t = releaseAdjustment d a + (d.core.lam - d.h) * (t - a) by
          have h := primitive_increment (g := fun v => releaseSlope d v + d.core.lam)
            ((releaseSlope_contDiff d).continuous.add continuous_const) a t (d.core.lam - d.h) ?_
          · simpa [releaseAdjustment, mul_comm (t - a)] using h
          · intro v hv
            rw [releaseSlope_late d (ha.trans (uIcc_of_le hat ▸ hv).1)]
            ring) d (show d.rampEnd ≤ a - d.releaseStart by linarith) hat), exp_add]
      calc
        _ = ((radialAmplitude d.core.P d.core.dropLength d.core.lam a / 2) *
            exp (releaseAdjustment d (a - d.releaseStart))) *
          (exp (-(1 / 2 + d.core.lam) * (y - a)) *
            exp ((d.core.lam - d.h) * ((y - d.releaseStart) - (a - d.releaseStart)))) := by ring
        _ = _ := by rw [(show exp (-(1 / 2 + d.core.lam) * (y - a)) *
          exp ((d.core.lam - d.h) * ((y - d.releaseStart) - (a - d.releaseStart))) =
          exp (-(1 / 2 + d.h) * (y - a)) by
            rw [← exp_add]
            congr 1
            ring)]) (show d.releaseStart + d.rampEnd ≤ tailStart d by
            dsimp [tailStart]
            linarith [decayHold_pos d]) hy]
  rw [(show exp (-(1 / 2 + d.h) * (y - tailStart d)) =
      exp ((1 / 2 + d.h) * tailStart d) * exp (-(1 / 2 + d.h) * y) by
      rw [← exp_add]
      congr 1
      ring)]
  unfold powerConstant
  ring

theorem finalAngular_eventual_power d eta {y}
    (hy : tailEnd d ≤ y) :
    finalAngular d (y, eta) = powerConstant d * exp (-(1 / 2 + d.h) * y) := by grind [mul_one, tailEnd, finalAngular_tail, tailShape_late]

/-! ## The prescribed taper is an actual backward lag solution -/

def tailRate (d : TailData) (t : ℝ) : ℝ := 1 + tailLogSlope d t

def weightedTailDerivative (d : TailData) (t : ℝ) : ℝ :=
  exp ((1 - d.h) * t) * tailShapeDeriv d t

theorem weightedTailDerivative_contDiff d :
    ContDiff ℝ ∞ (weightedTailDerivative d) :=
  (contDiff_const.mul contDiff_id).exp.mul (tailShapeDeriv_contDiff d)

def tailNumerator (d : TailData) (t : ℝ) : ℝ :=
  exp (-(1 - d.h) * t) *
    (primitive (weightedTailDerivative d) 3 - primitive (weightedTailDerivative d) t)

def tailLag (d : TailData) (t : ℝ) : ℝ := tailNumerator d t / tailShape d t

theorem tailLag_hasDerivAt d t :
    HasDerivAt (tailLag d)
      (-tailRate d t * tailLag d t - tailShapeDeriv d t / tailShape d t) t := by
  convert! (((show HasDerivAt (tailNumerator d)
      (-(1 - d.h) * tailNumerator d t - tailShapeDeriv d t) t by
         convert! ((((hasDerivAt_id t).const_mul (-(1 - d.h))).exp).mul
             ((hasDerivAt_const t (primitive (weightedTailDerivative d) 3)).sub
               (primitive_hasDerivAt (weightedTailDerivative_contDiff d).continuous t))) using 1
         dsimp [tailNumerator, weightedTailDerivative]
         linarith [congrArg (fun x => x * tailShapeDeriv d t) (show exp (-(1 - d.h) * t) * exp ((1 - d.h) * t) = 1 by
             rw [← exp_add]
             convert! exp_zero using 1 ; ring_nf)])).div (tailShape_hasDerivAt d t)
       (tailShape_pos d t).ne') using 1
  dsimp [tailLag, tailRate, tailLogSlope]
  field_simp [((tailShape_pos d t).ne')] ; ring

def holdLag (d : TailData) (t : ℝ) : ℝ :=
  releaseLag d d.rampEnd * exp (-(1 - d.h) * t)

theorem holdLag_hasDerivAt d t :
    HasDerivAt (holdLag d) (-(1 - d.h) * holdLag d t) t := by
  convert! (((hasDerivAt_id t).const_mul (-(1 - d.h))).exp).const_mul
    (releaseLag d d.rampEnd) using 1 ; simp [holdLag] ; ring

theorem holdLag_matches d :
    holdLag d 0 = releaseLag d d.rampEnd ∧ holdLag d (decayHold d) = tailLag d 0 := by
  constructor
  · simp [holdLag]
  · rw [(fun d ↦ show tailLag d 0 = tailDebt d by
      simp [tailLag, tailNumerator, weightedTailDerivative, primitive, tailDebt,
        tailShape_early d (show (0 : ℝ) ≤ 1 by norm_num)])]
    exact decayHold_hits_target d

/-! ## The exact flattening slope and the unchanged axial histories -/

def flatteningSlope (d : TailData) (y eta : ℝ) : ℝ :=
  -d.core.lam + (deriv sigma ((y - d.core.endpoint) / flattenLength) / flattenLength) *
    (logShape eta - log 2)

theorem flatteningSlope_bounds d y eta (heta : eta ^ 2 ≤ 1) :
    -d.core.lam - 1 / 10 ≤ flatteningSlope d y eta ∧
      flatteningSlope d y eta ≤ -d.core.lam := by
  have hJ0 : 0 ≤ logShape eta := log_nonneg (by linarith [sq_nonneg eta])
  have hJ1 : logShape eta ≤ log 2 :=
    log_le_log (by positivity) (by linarith)
  have hE : 0 < log 2 := log_pos (by norm_num)
  have hA : deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (log 2 - logShape eta) ≤ stepBound * log 2 := by
    have h := mul_le_mul_of_nonneg_right (sigma_derivative_le ((y - d.core.endpoint) / flattenLength)) (sub_nonneg.2 hJ1)
    linarith [mul_nonneg (le_trans (by norm_num) stepBound_ge_one : 0 ≤ stepBound) hJ0]
  have hD : stepBound * log 2 ≤ flattenLength / 10 := by
    unfold flattenLength
    linarith
  have hB : (deriv sigma ((y - d.core.endpoint) / flattenLength) *
      (log 2 - logShape eta)) / flattenLength ≤ 1 / 10 := by
    apply (div_le_iff₀ flattenLength_pos).2
    linarith
  have hC := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (sigma_derivative_nonneg ((y - d.core.endpoint) / flattenLength)) flattenLength_pos.le) (sub_nonpos.2 hJ1)
  unfold flatteningSlope
  constructor
  · grind
  · linarith

theorem flattened_hasDerivAt d eta {y}
    (hy : d.core.endpoint ≤ y) :
    HasDerivAt (fun t => flattened d (t, eta))
      (flattened d (y, eta) * (flatteningSlope d y eta - 1 / 2)) y := by
  convert! ((radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).mul_const (shape eta)).mul (((((sigma_contDiff.differentiable (by simp)
      ((y - d.core.endpoint) / flattenLength)).hasDerivAt).comp y (((hasDerivAt_id y).sub_const d.core.endpoint).div_const flattenLength)).mul_const (logShape eta - log 2)).exp) using 1
  dsimp [flattened, angular, flattenFactor, flatteningSlope]
  rw [(slope_hold d.core.dropLength_pos.le ((coreEndpoint_ge_hold d).trans hy : d.core.dropLength + 2 ≤ y) (lam := d.core.lam))]
  ring

theorem carrier_hasDerivAt d {y} (hy : d.releaseStart ≤ y) :
    HasDerivAt (carrier d)
      (carrier d y * (releaseSlope d (y - d.releaseStart) - 1 / 2)) y := by
  convert! (((radialAmplitude_hasDerivAt d.core.P d.core.dropLength d.core.lam y).div_const 2).mul ((primitive_hasDerivAt (g := fun t => releaseSlope d t + d.core.lam)
      ((releaseSlope_contDiff d).continuous.add continuous_const) (y - d.releaseStart)).comp y ((hasDerivAt_id y).sub_const d.releaseStart)).exp) using 1
  dsimp [carrier, releaseAdjustment]
  rw [(slope_hold d.core.dropLength_pos.le (show d.core.dropLength + 2 ≤ y by
      have h0 := coreEndpoint_ge_hold d
      dsimp [Parameters.holdStart] at h0
      linarith [flattenEnd_gt_core d, releaseStart_gt_flattenEnd d]) (lam := d.core.lam))]
  ring

def profileSlope (d : TailData) (y : ℝ) : ℝ :=
  releaseSlope d (y - d.releaseStart) + tailShapeDeriv d (y - tailStart d) / tailShape d (y - tailStart d)

theorem finalAngular_hasDerivAt_on_release d eta {y}
    (hy : d.releaseStart ≤ y) :
    HasDerivAt (fun t => finalAngular d (t, eta))
      (finalAngular d (y, eta) * (profileSlope d y - 1 / 2)) y := by
  have hA : d.flattenEnd < y := (releaseStart_gt_flattenEnd d).trans_le hy
  convert! (((carrier_hasDerivAt d hy).mul (((tailShape_hasDerivAt d (y - tailStart d)).comp y
      ((hasDerivAt_id y).sub_const (tailStart d))).div_const (1 - d.rho))).congr_of_eventuallyEq (show (fun t => finalAngular d (t, eta)) =ᶠ[𝓝 y]
      (fun t => carrier d t * (tailShape d (t - tailStart d) / (1 - d.rho))) by
      filter_upwards [lt_mem_nhds hA] with t ht
      exact finalAngular_uniform d eta ht.le)) using 1
  rw [finalAngular_uniform d eta hA.le]
  dsimp [profileSlope]
  field_simp [((tailShape_pos d (y - tailStart d)).ne'), (show 1 - d.rho ≠ 0 by linarith [d.rho_lt_half])] ; ring

theorem finalAngular_log_hasDerivAt_on_release d eta {y}
    (hy : d.releaseStart ≤ y) :
    HasDerivAt (fun t => log (finalAngular d (t, eta)))
      (profileSlope d y - 1 / 2) y := by
  have hp := (finalAngular_pos d (y, eta)).ne'
  convert! (finalAngular_hasDerivAt_on_release d eta hy).log hp using 1
  field_simp

theorem profileSlope_tail d {y} (hy : tailStart d ≤ y) :
    profileSlope d y = tailLogSlope d (y - tailStart d) := by
  unfold profileSlope tailLogSlope
  rw [releaseSlope_late d (show d.rampEnd ≤ y - d.releaseStart by
      dsimp [tailStart] at hy
      linarith [decayHold_pos d])]

/-- The last four log units are available for the separate angular reset. -/
theorem uniformWait_gt_twentyseven (d : TailData) : 27 < d.uniformWait := by
  have h := one_sub_inv_le_log_of_pos (one_div_pos.2 d.core.lam_pos)
  simp [one_div, inv_inv] at h
  dsimp [TailData.uniformWait]
  simp [one_div]
  linarith [d.core.lam_lt]

end NavierStokes.OutgoingTail
