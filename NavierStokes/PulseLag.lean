module

public import NavierStokes.CorrectedPulseAmplitude
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import NavierStokes.OutgoingPulseBounds
public import NavierStokes.PulseAmplitude
open Real

@[expose] public section

/-!
# The actual outgoing pulse lag

The exponential convolution is expanded by two integrations by parts.
The resulting remainder is controlled by the actual second derivative of
the forcing, with constants uniform in the pulse duration.
-/

noncomputable section

namespace NavierStokes.PulseLag

open Set MeasureTheory
open scoped Topology ContDiff

noncomputable def kernel (β y t : ℝ) : ℝ := exp (-β * (y - t))

noncomputable def convolution (β : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, kernel β y t * f t

noncomputable def lag (β m₀ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  m₀ * exp (-β * y) + convolution β f y

theorem kernel_pos β y t : 0 < kernel β y t := exp_pos _

theorem kernel_continuous β y : Continuous (kernel β y) :=
  continuous_exp.comp (continuous_const.fun_mul (continuous_const.sub continuous_id))

theorem kernel_hasDerivAt β y t :
    HasDerivAt (kernel β y) (β * kernel β y t) t := by
  convert! (((hasDerivAt_const t y).fun_sub (hasDerivAt_id t)).const_mul (-β)).exp using 1
  simp [kernel, id_eq]
  ring

theorem kernel_integral {β} (hβ : β ≠ 0) y :
    (∫ t in (0 : ℝ)..y, kernel β y t) = (1 - exp (-β * y)) / β := by
  have hd (t : ℝ) : HasDerivAt (kernel β y · / β) (kernel β y t) t := by
    convert! (kernel_hasDerivAt β y t).div_const β using 1
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((kernel_continuous β y).intervalIntegrable 0 y)
  simpa only [kernel, sub_self, mul_zero, exp_zero, sub_zero, div_sub_div_same] using he

theorem convolution_abs_le {β M y} (hβ : 0 < β) (hM : 0 ≤ M) (hy : 0 ≤ y)
    {f} (hf : Continuous f) (hbound : ∀ t ∈ Icc (0 : ℝ) y, |f t| ≤ M) :
    |convolution β f y| ≤ M / β := by
  have hi : IntervalIntegrable (fun t => kernel β y t * f t) volume 0 y :=
    ((kernel_continuous β y).fun_mul hf).intervalIntegrable 0 y
  have hj : IntervalIntegrable (kernel β y · * M) volume 0 y :=
    ((kernel_continuous β y).fun_mul continuous_const).intervalIntegrable 0 y
  calc
    |convolution β f y| ≤ ∫ t in (0 : ℝ)..y, |kernel β y t * f t| := by
      simpa only [convolution, norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := fun t => kernel β y t * f t) hy)
    _ ≤ ∫ t in (0 : ℝ)..y, kernel β y t * M := by
      apply intervalIntegral.integral_mono_on hy hi.norm hj
      intro t ht
      rw [norm_eq_abs, abs_mul, abs_of_pos (kernel_pos β y t)]
      exact mul_le_mul_of_nonneg_left (hbound t ht) (kernel_pos β y t).le
    _ = M * ((1 - exp (-β * y)) / β) := by
      rw [intervalIntegral.integral_mul_const, kernel_integral hβ.ne']
      ring
    _ ≤ M / β := by
      have he : 0 ≤ exp (-β * y) := (exp_pos _).le
      have hA : (1 - exp (-β * y)) / β ≤ 1 / β :=
        div_le_div_of_nonneg_right (by linarith) hβ.le
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hA hM

/-- Exact second-order integration-by-parts identity, including the
initial boundary terms. -/
theorem convolution_second_order {β} (hβ : β ≠ 0)
    {f f₁ f₂} (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (hf₂ : Continuous f₂) y :
    convolution β f y = f y / β - f₁ y / β ^ 2 -
      exp (-β * y) * (f 0 / β - f₁ 0 / β ^ 2) + convolution β f₂ y / β ^ 2 := by
  have hd (t : ℝ) : HasDerivAt
      (fun s => kernel β y s * (f s / β - f₁ s / β ^ 2))
      (kernel β y t * f t - (kernel β y t * f₂ t) / β ^ 2) t := by
    convert! (kernel_hasDerivAt β y t).fun_mul ((hf t).div_const β |>.fun_sub
      ((hf₁ t).div_const (β ^ 2))) using 1
    field_simp ; ring
  have hi : IntervalIntegrable (fun t => kernel β y t * f t) volume 0 y :=
    ((kernel_continuous β y).fun_mul (continuous_iff_continuousAt.2 (fun t => (hf t).continuousAt) : Continuous f)).intervalIntegrable 0 y
  have hi₂ : IntervalIntegrable (fun t => (kernel β y t * f₂ t) / β ^ 2) volume 0 y :=
    (((kernel_continuous β y).fun_mul hf₂).div_const (β ^ 2)).intervalIntegrable 0 y
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.sub hi₂)
  rw [intervalIntegral.integral_sub hi hi₂, intervalIntegral.integral_div] at he
  simp only [kernel, sub_self, mul_zero, exp_zero, one_mul, sub_zero] at he
  dsimp only [convolution, kernel]
  linarith

theorem lag_second_order_error {β M y} (hβ : 0 < β) (hM : 0 ≤ M) (hy : 0 ≤ y)
    {f f₁ f₂} (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (hf₂ : Continuous f₂)
    (hzero : f 0 = 0) (hzero₁ : f₁ 0 = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) y, |f₂ t| ≤ M) m₀ :
    |lag β m₀ f y - (f y / β - f₁ y / β ^ 2 + m₀ * exp (-β * y))| ≤ M / β ^ 3 := by
  have he := convolution_second_order hβ.ne' hf hf₁ hf₂ y
  rw [hzero, hzero₁] at he
  simp [zero_div, sub_zero, mul_zero] at he
  have hA : lag β m₀ f y - (f y / β - f₁ y / β ^ 2 + m₀ * exp (-β * y)) =
      convolution β f₂ y / β ^ 2 := by rw [lag, he]; ring
  rw [hA, abs_div, abs_of_pos (sq_pos_of_pos hβ)]
  have hb := div_le_div_of_nonneg_right (convolution_abs_le hβ hM hy hf₂ hbound)
    (sq_nonneg β)
  refine hb.trans_eq ?_
  rw [div_div]
  congr 1
  ring

section ActualPulse

open OutgoingSchedule OutgoingPulseBounds

noncomputable def decay (c : Parameters) : ℝ := 1 / 2 - c.lam

theorem decay_pos c : 0 < decay c := by
  dsimp [decay]
  linarith [c.lam_lt]

theorem decay_inv_cube_le c {M} (hM : 0 ≤ M) :
    M / decay c ^ 3 ≤ 16 * M := by
  have hd : (2 / 5 : ℝ) ≤ decay c := by dsimp [decay]; linarith [c.lam_lt]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) hd 3
  have hb : 1 ≤ 16 * decay c ^ 3 := by norm_num at hp; linarith
  apply (div_le_iff₀ (pow_pos (decay_pos c) 3)).2
  linarith [mul_le_mul_of_nonneg_right hb hM]

/-- The exponential correction is smaller than a fixed quadratic rate,
uniformly for every positive lambda. -/
theorem exponential_correction_quadratic {lam} (hlam : 0 < lam) :
    exp (-(1 / (4 * lam))) ≤ 64 * lam ^ 2 := by
  have hx : 0 < 1 / (8 * lam) := by positivity
  have hs := pow_le_pow_left₀ hx.le (by linarith [add_one_le_exp (1 / (8 * lam))] : 1 / (8 * lam) ≤ Real.exp (1 / (8 * lam))) 2
  rw [← exp_nat_mul] at hs
  have hi := one_div_le_one_div_of_le (sq_pos_of_pos hx) hs
  norm_num only [Nat.cast_ofNat] at hi
  rw [(by ring : (2 : ℝ) * (1 / (8 * lam)) = 1 / (4 * lam)), one_div, ← exp_neg] at hi
  convert! hi using 1
  field_simp ; ring

noncomputable def mainSecondBound : ℝ := 1 + Classical.choose
  (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 2)

theorem mainSecondBound_pos : 0 < mainSecondBound := by
  have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
    mainPulse_contDiff mainPulse_hasCompactSupport 2)).1
  dsimp [mainSecondBound]
  linarith

noncomputable def forcing (c : Parameters) (q A y : ℝ) : ℝ :=
  A * mainPulse (c.lam * y) + affineProfile c q A y

theorem forcing_contDiff c q A : ContDiff ℝ ∞ (forcing c q A) :=
  (contDiff_const.mul (mainPulse_contDiff.comp (contDiff_const.mul contDiff_id))).add
    (affineProfile_contDiff c q A)

theorem forcing_eq_pulseRatio c amp eta y :
    forcing c (parameterPolynomial eta) (amp eta) y = pulseRatio c amp (y, eta) := by
  rw [pulseRatio, correction_log_eq_affineProfile]
  rfl

theorem affineProfile_zero_left c q A {y} (hy : y ≤ 0) :
    affineProfile c q A y = 0 := by
  simp [affineProfile, (fun j ↦ show logTemplate (y - center c j) = 0 by
      rw [← bump_log_translate]
      by_contra hb
      have hA := LocalizedMomentRepair.bump_tsupport_subset_open
        (c.lower j) (c.upper j) (c.lower_lt_upper j) (subset_tsupport _ hb)
      have hey : exp y ≤ 1 := by simpa [exp_zero] using exp_le_exp.2 hy
      linarith [c.one_lt_lower j, hA.1]), mul_zero, Finset.sum_const_zero]

theorem forcing_zero_left c q A {y} (hy : y ≤ 0) :
    forcing c q A y = 0 := by
  rw [forcing, mainPulse_zero_left (mul_nonpos_of_nonneg_of_nonpos c.lam_pos.le hy),
    affineProfile_zero_left c q A hy]
  ring

theorem deriv_zero_of_zero_left {f : ℝ → ℝ} (hf : ∀ y ≤ 0, f y = 0) : deriv f 0 = 0 := ((hasDerivWithinAt_const 0 (Iic 0) 0).congr (fun y hy => hf y hy) (hf 0 le_rfl) : HasDerivWithinAt f 0 (Iic 0) 0).deriv_eq_zero (uniqueDiffOn_Iic 0 0 self_mem_Iic)

theorem forcing_jet_formula c q A k y :
    iteratedDeriv k (forcing c q A) y =
      A * c.lam ^ k * iteratedDeriv k mainPulse (c.lam * y) +
        iteratedDeriv k (affineProfile c q A) y := by
  have hm : ContDiff ℝ k (fun t => mainPulse (c.lam * t)) :=
    (mainPulse_contDiff.comp (contDiff_const.mul contDiff_id)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  change iteratedDeriv k ((fun t => A * mainPulse (c.lam * t)) + affineProfile c q A) y = _
  rw [iteratedDeriv_add (contDiff_const.mul hm).contDiffAt ((affineProfile_contDiff c q A).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) : ContDiff ℝ k (affineProfile c q A)).contDiffAt,
    iteratedDeriv_const_mul A hm.contDiffAt,
    iteratedDeriv_comp_const_mul (mainPulse_contDiff.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)) c.lam]
  ring

noncomputable def forcingBound (P m : ℝ) : ℝ := mainSecondBound + 64 * correctionJetBound P m 2

theorem forcingBound_pos {P} (hP : 0 < P) m : 0 < forcingBound P m := by grind [forcingBound, correctionJetBound_pos, mainSecondBound_pos]

theorem forcing_second_bound c (hsmall : c.lam ≤ 1 / 120)
    q A y : |iteratedDeriv 2 (forcing c q A) y| ≤
      forcingBound c.P c.m * (|q| + |A|) * c.lam ^ 2 := by
  rw [forcing_jet_formula]
  have hc := affineProfile_jet_bound c hsmall q A 2 y
  have he := exponential_correction_quadratic c.lam_pos
  have hA := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg q] : |A| ≤ |q| + |A|)
    (mul_nonneg (sq_nonneg c.lam) mainSecondBound_pos.le)
  calc
    _ ≤ |A * c.lam ^ 2 * iteratedDeriv 2 mainPulse (c.lam * y)| +
        |iteratedDeriv 2 (affineProfile c q A) y| := abs_add_le _ _
    _ ≤ |A| * c.lam ^ 2 * mainSecondBound +
        correctionJetBound c.P c.m 2 * (64 * c.lam ^ 2) * (|q| + |A|) := add_le_add (show |A * c.lam ^ 2 * iteratedDeriv 2 mainPulse (c.lam * y)| ≤
      |A| * c.lam ^ 2 * mainSecondBound by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c.lam)]
            exact mul_le_mul_of_nonneg_left ((fun z ↦ show |iteratedDeriv 2 mainPulse z| ≤ mainSecondBound by
                have h := (Classical.choose_spec (LocalizedMomentRepair.smooth_compact_derivative_bound mainPulse
                  mainPulse_contDiff mainPulse_hasCompactSupport 2)).2 z
                dsimp [mainSecondBound]
                linarith) _) (by positivity)) (hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (correctionJetBound_pos c.P_pos c.m 2).le) (by positivity)) : |iteratedDeriv 2 (affineProfile c q A) y| ≤ correctionJetBound c.P c.m 2 * (64 * c.lam ^ 2) * (|q| + |A|))
    _ ≤ _ := by dsimp [forcingBound]; linarith

noncomputable def affineLag (c : Parameters) (q A y : ℝ) : ℝ :=
  lag (decay c) (prefixCoefficient c 0 * q) (forcing c q A) y

noncomputable def lagBound (P m : ℝ) : ℝ := 16 * forcingBound P m

theorem lagBound_pos {P} (hP : 0 < P) m : 0 < lagBound P m :=
  mul_pos (by norm_num) (forcingBound_pos hP m)

theorem affineLag_error c (hsmall : c.lam ≤ 1 / 120)
    q A {y} (hy : 0 ≤ y) :
    |affineLag c q A y - (forcing c q A y / decay c -
      deriv (forcing c q A) y / decay c ^ 2 +
        (prefixCoefficient c 0 * q) * exp (-decay c * y))| ≤
      lagBound c.P c.m * (|q| + |A|) * c.lam ^ 2 := by
  have hf := forcing_contDiff c q A
  have hd : ∀ t, HasDerivAt (forcing c q A) (deriv (forcing c q A) t) t :=
    fun t => (hf.differentiable (by simp) t).hasDerivAt
  have hd₁ : ∀ t, HasDerivAt (deriv (forcing c q A))
      (iteratedDeriv 2 (forcing c q A) t) t := by
    intro t
    simpa [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hf.differentiable_iteratedDeriv 1 (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 1) t).hasDerivAt
  have hc₂ := hf.continuous_iteratedDeriv 2 (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hM : 0 ≤ forcingBound c.P c.m * (|q| + |A|) * c.lam ^ 2 := by
    have hp := forcingBound_pos c.P_pos c.m
    positivity
  have he := lag_second_order_error (decay_pos c) hM hy hd hd₁ hc₂
    (forcing_zero_left c q A le_rfl)
    (deriv_zero_of_zero_left (fun t ht => forcing_zero_left c q A ht))
    (fun t _ => forcing_second_bound c hsmall q A t) (prefixCoefficient c 0 * q)
  exact he.trans ((decay_inv_cube_le c hM).trans_eq (by dsimp [lagBound]; ring))

/-- The actual radial mass average divided by the actual angular profile,
at pulse-relative log time `y`. -/
noncomputable def normalizedLag (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  massMoment c amp eta (c.pulseStart + y) /
    (exp (c.pulseStart + y) *
      angular c.P c.dropLength c.lam (c.pulseStart + y, eta))

theorem pulse_denominator c eta {y} (hy : 0 ≤ y) :
    exp (c.pulseStart + y) * angular c.P c.dropLength c.lam (c.pulseStart + y, eta) =
      (momentScale c 0 * shape eta) * exp (decay c * y) := by
  rw [angular_pulse c eta (by linarith)]
  rw [(by ring : c.pulseStart + y - c.pulseStart = y), exp_add]
  have he : exp y * exp (-(1 / 2 + c.lam) * y) = exp (decay c * y) := by
    rw [← exp_add]
    congr 1
    dsimp [decay]
    ring
  norm_num only [momentScale, ite_eq_left rfl]
  simp [ite_true]
  calc
    _ = (exp c.pulseStart * pulseAmplitude c * shape eta) *
        (exp y * exp (-(1 / 2 + c.lam) * y)) := by ring
    _ = _ := by rw [he]

theorem massMoment_pulse c amp eta
    {y} (hy : 0 ≤ y) :
    massMoment c amp eta (c.pulseStart + y) = massMoment c amp eta c.pulseStart +
      (momentScale c 0 * shape eta) *
        ∫ t in (0 : ℝ)..y, exp (decay c * t) * forcing c (parameterPolynomial eta) (amp eta) t := by
  let g : ℝ → ℝ := fun t => exp t * axial c amp (t, eta)
  have hg : Continuous g := continuous_exp.mul (axial_radial_contDiff c amp eta).continuous
  have hC := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 c.pulseStart)
    (hg.intervalIntegrable (μ := volume) c.pulseStart (c.pulseStart + y))
  have hA := intervalIntegral.integral_comp_add_left (a := 0) (b := y) g c.pulseStart
  simp only [add_zero] at hA
  change (4 * eta + ∫ t in (0 : ℝ)..c.pulseStart + y, g t) =
    (4 * eta + ∫ t in (0 : ℝ)..c.pulseStart, g t) + _
  rw [← hC, (show (∫ t in c.pulseStart..c.pulseStart + y, g t) =
      (momentScale c 0 * shape eta) *
        ∫ t in (0 : ℝ)..y, exp (decay c * t) * forcing c (parameterPolynomial eta) (amp eta) t by
      rw [← hA, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) y := by simpa only [uIcc_of_le hy] using ht
      have h := mass_integrand_pulse c amp eta (y := c.pulseStart + t) (by linarith [ht'.1])
      have hD : c.pulseStart + t - c.pulseStart = t := by ring
      rw [hD, radialPulse_exp, ← forcing_eq_pulseRatio] at h
      have hB : c.exponents 0 + 1 = decay c := by norm_num [Parameters.exponents, decay]; ring
      rw [hB] at h
      exact h)]
  ring

/-- The exact exponential-convolution representation of the actual lag;
it is derived from the radial mass integral. -/
theorem normalizedLag_eq_affineLag c amp eta
    {y} (hy : 0 ≤ y) :
    normalizedLag c amp eta y = affineLag c (parameterPolynomial eta) (amp eta) y := by
  have hA := normalized_mass_prefix c amp eta
  have hd0 := pulse_denominator c eta (y := 0) le_rfl
  simp [add_zero, mul_zero, exp_zero, mul_one] at hd0
  rw [hd0] at hA
  have hB : massMoment c amp eta c.pulseStart =
      (prefixCoefficient c 0 * parameterPolynomial eta) * (momentScale c 0 * shape eta) := by
    apply (div_eq_iff (ne_of_gt (mul_pos (momentScale_pos c 0) (shape_pos eta)) : momentScale c 0 * shape eta ≠ 0)).1
    simpa [parameterPolynomial, mul_assoc] using hA
  rw [normalizedLag, massMoment_pulse c amp eta hy, pulse_denominator c eta hy, hB,
    affineLag, lag, (fun β f y ↦ show convolution β f y = exp (-β * y) * ∫ t in (0 : ℝ)..y, exp (β * t) * f t by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp [kernel]
        rw [show -β * (y - t) = -β * y + β * t by ring, exp_add]
        ring)]
  rw [(by rw [show -decay c * y = -(decay c * y) by ring, exp_neg] : Real.exp (-decay c * y) = (Real.exp (decay c * y))⁻¹)]
  field_simp [(momentScale_pos c 0).ne', (shape_pos eta).ne']

theorem normalizedLag_error c (hsmall : c.lam ≤ 1 / 120)
    amp {eta} (heta : |eta| ≤ 1) {y} (hy : 0 ≤ y) :
    |normalizedLag c amp eta y - (pulseRatio c amp (y, eta) / decay c -
      deriv (fun t => pulseRatio c amp (t, eta)) y / decay c ^ 2 +
        (prefixCoefficient c 0 * parameterPolynomial eta) * exp (-decay c * y))| ≤
      lagBound c.P c.m * (2 + |amp eta|) * c.lam ^ 2 := by
  have hA : (fun t => pulseRatio c amp (t, eta)) =
      forcing c (parameterPolynomial eta) (amp eta) := by
    funext t
    exact (forcing_eq_pulseRatio c amp eta t).symm
  rw [normalizedLag_eq_affineLag c amp eta hy, hA,
    ← forcing_eq_pulseRatio c amp eta y]
  apply (affineLag_error c hsmall _ _ hy).trans
  have hq := parameterPolynomial_bound heta
  have hB := lagBound_pos c.P_pos c.m
  gcongr

theorem forcing_jet_decomposition c q A k y :
    iteratedDeriv k (forcing c q A) y =
      q * iteratedDeriv k (forcing c 1 0) y + A * iteratedDeriv k (forcing c 0 1) y := by
  rw [forcing_jet_formula, forcing_jet_formula, forcing_jet_formula,
    affineProfile_jet_decomposition c q A k y]
  ring

theorem affineLag_decomposition c q A y :
    affineLag c q A y = q * affineLag c 1 0 y + A * affineLag c 0 1 y := by
  have hF : forcing c q A = fun t => q * forcing c 1 0 t + A * forcing c 0 1 t := by
    funext t
    simpa [iteratedDeriv_zero] using forcing_jet_decomposition c q A 0 t
  simp [affineLag, lag]
  rw [hF, (fun (β q A y : ℝ) {f g : ℝ → ℝ}
      (hf : Continuous f) (hg : Continuous g) ↦ show convolution β (fun t => q * f t + A * g t) y =
        q * convolution β f y + A * convolution β g y by
      have heq : (fun t => kernel β y t * (q * f t + A * g t)) =
          (fun t => q * (kernel β y t * f t) + A * (kernel β y t * g t)) := by
        funext t
        ring
      unfold convolution
      rw [heq, intervalIntegral.integral_add
        ((continuous_const.fun_mul ((kernel_continuous β y).fun_mul hf)).intervalIntegrable 0 y)
        ((continuous_const.fun_mul ((kernel_continuous β y).fun_mul hg)).intervalIntegrable 0 y),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]) (decay c) q A y
    (forcing_contDiff c 1 0).continuous (forcing_contDiff c 0 1).continuous]
  ring

theorem affineLag_eta_hasDerivAt c {amp} {eta amp'}
    (ha : HasDerivAt amp amp' eta) y :
    HasDerivAt (fun t => affineLag c (parameterPolynomial t) (amp t) y)
      (affineLag c (1 + 3 * eta ^ 2) amp' y) eta := by
  have hF : (fun t => affineLag c (parameterPolynomial t) (amp t) y) =
      (fun t => parameterPolynomial t * affineLag c 1 0 y + amp t * affineLag c 0 1 y) := by
    funext t
    exact affineLag_decomposition c _ _ y
  rw [hF, affineLag_decomposition c (1 + 3 * eta ^ 2) amp' y]
  exact ((parameterPolynomial_hasDerivAt eta).mul_const _).add (ha.mul_const _)

theorem normalizedLag_eta_hasDerivAt c {amp} {eta amp'}
    (ha : HasDerivAt amp amp' eta) {y} (hy : 0 ≤ y) :
    HasDerivAt (normalizedLag c amp · y)
      (affineLag c (1 + 3 * eta ^ 2) amp' y) eta := by grind [affineLag_eta_hasDerivAt, Filter.Eventually.of_forall, normalizedLag_eq_affineLag]

noncomputable def affineError (c : Parameters) (q A y : ℝ) : ℝ :=
  affineLag c q A y - (forcing c q A y / decay c - deriv (forcing c q A) y / decay c ^ 2 +
    (prefixCoefficient c 0 * q) * exp (-decay c * y))

theorem affineError_decomposition c q A y :
    affineError c q A y = q * affineError c 1 0 y + A * affineError c 0 1 y := by
  have h₀ := forcing_jet_decomposition c q A 0 y
  have h₁ := forcing_jet_decomposition c q A 1 y
  simp [iteratedDeriv_zero] at h₀
  simp [iteratedDeriv_one] at h₁
  simp [affineError]
  rw [affineLag_decomposition c q A y, h₀, h₁]
  ring

theorem affineError_eta_hasDerivAt c {amp} {eta amp'}
    (ha : HasDerivAt amp amp' eta) y :
    HasDerivAt (fun t => affineError c (parameterPolynomial t) (amp t) y)
      (affineError c (1 + 3 * eta ^ 2) amp' y) eta := by
  have hF : (fun t => affineError c (parameterPolynomial t) (amp t) y) =
      (fun t => parameterPolynomial t * affineError c 1 0 y + amp t * affineError c 0 1 y) := by
    funext t
    exact affineError_decomposition c _ _ y
  rw [hF, affineError_decomposition c (1 + 3 * eta ^ 2) amp' y]
  exact ((parameterPolynomial_hasDerivAt eta).mul_const _).add (ha.mul_const _)

/-- Error in the two-term expansion of the actual normalized mass lag,
with its exact exponentially decaying initial value retained. -/
noncomputable def pulseError (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  normalizedLag c amp eta y - (pulseRatio c amp (y, eta) / decay c -
    deriv (fun t => pulseRatio c amp (t, eta)) y / decay c ^ 2 +
      (prefixCoefficient c 0 * parameterPolynomial eta) * exp (-decay c * y))

theorem pulseError_eq_affineError c amp eta
    {y} (hy : 0 ≤ y) :
    pulseError c amp eta y = affineError c (parameterPolynomial eta) (amp eta) y := by
  have hF : (fun t => pulseRatio c amp (t, eta)) = forcing c (parameterPolynomial eta) (amp eta) := by grind [forcing_eq_pulseRatio]
  rw [pulseError, affineError, normalizedLag_eq_affineLag c amp eta hy, hF,
    ← forcing_eq_pulseRatio c amp eta y]

theorem pulseError_eta_hasDerivAt c {amp} {eta amp'}
    (ha : HasDerivAt amp amp' eta) {y} (hy : 0 ≤ y) :
    HasDerivAt (pulseError c amp · y)
      (affineError c (1 + 3 * eta ^ 2) amp' y) eta := by grind [affineError_eta_hasDerivAt, Filter.Eventually.of_forall, pulseError_eq_affineError]

noncomputable def scaledPulse (c : Parameters) (amp : ℝ → ℝ) (eta z : ℝ) : ℝ :=
  pulseRatio c amp (z / c.lam, eta)

theorem scaledPulse_deriv c amp eta y :
    c.lam * deriv (scaledPulse c amp eta) (c.lam * y) =
      deriv (fun t => pulseRatio c amp (t, eta)) y := by
  have hF : (fun t => pulseRatio c amp (t, eta)) = forcing c (parameterPolynomial eta) (amp eta) := by grind [forcing_eq_pulseRatio]
  have hf := forcing_contDiff c (parameterPolynomial eta) (amp eta)
  rw [(show HasDerivAt (scaledPulse c amp eta)
      (deriv (forcing c (parameterPolynomial eta) (amp eta)) y / c.lam) (c.lam * y) by
      have hA : scaledPulse c amp eta =
          fun z => forcing c (parameterPolynomial eta) (amp eta) (z / c.lam) := by
        funext z
        exact (forcing_eq_pulseRatio c amp eta (z / c.lam)).symm
      rw [hA]
      have h := ((hf.differentiable (by simp) ((c.lam * y) / c.lam)).hasDerivAt).comp (c.lam * y)
        ((hasDerivAt_id (c.lam * y)).div_const c.lam)
      simpa [Function.comp_def, id_eq, mul_div_cancel_left₀ y c.lam_pos.ne', one_div,
        mul_inv_rev, mul_one, one_mul, div_eq_mul_inv] using h).deriv, hF]
  field_simp [c.lam_pos.ne']

noncomputable def fullError (c : Parameters) (amp : ℝ → ℝ) (eta y : ℝ) : ℝ :=
  normalizedLag c amp eta y - (pulseRatio c amp (y, eta) / decay c -
    c.lam * deriv (scaledPulse c amp eta) (c.lam * y) / decay c ^ 2)

theorem fullError_eq c amp eta y :
    fullError c amp eta y = pulseError c amp eta y +
      (prefixCoefficient c 0 * parameterPolynomial eta) * exp (-decay c * y) := by
  rw [(fun c amp (eta y : ℝ) ↦ show pulseError c amp eta y = normalizedLag c amp eta y -
        (pulseRatio c amp (y, eta) / decay c -
          c.lam * deriv (scaledPulse c amp eta) (c.lam * y) / decay c ^ 2 +
          (prefixCoefficient c 0 * parameterPolynomial eta) * exp (-decay c * y)) by
      rw [scaledPulse_deriv]
      rfl), fullError]
  ring

theorem fullError_eta_hasDerivAt c {amp} {eta amp'}
    (ha : HasDerivAt amp amp' eta) {y} (hy : 0 ≤ y) :
    HasDerivAt (fullError c amp · y)
      (affineError c (1 + 3 * eta ^ 2) amp' y +
        (prefixCoefficient c 0 * (1 + 3 * eta ^ 2)) * exp (-decay c * y)) eta := by
  have hA : (fullError c amp · y) = fun t => pulseError c amp t y +
      (prefixCoefficient c 0 * parameterPolynomial t) * exp (-decay c * y) := by
    funext t
    exact fullError_eq c amp t y
  rw [hA]
  exact (pulseError_eta_hasDerivAt c ha hy).add
    (((parameterPolynomial_hasDerivAt eta).const_mul _).mul_const _)

theorem initial_memory_bound c
    (hwait : c.wait = 60 * log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    q {y} (hy : 0 ≤ y) :
    |(prefixCoefficient c 0 * q) * exp (-decay c * y)| ≤
      prefixBound c.P c.m 0 * |q| * c.lam ^ 2 := by
  have hp := prefixCoefficient_small c hwait hsmall 0
  have he : exp (-decay c * y) ≤ 1 :=
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (decay_pos c).le) hy)
  have hA : c.lam ^ 29 ≤ c.lam ^ 2 :=
    pow_le_pow_of_le_one c.lam_pos.le (by linarith [c.lam_lt]) (by norm_num)
  have hP := prefixBound_pos c.P_pos c.m 0
  calc
    _ = |prefixCoefficient c 0| * |q| * exp (-decay c * y) := by
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ (prefixBound c.P c.m 0 * c.lam ^ 29) * |q| * 1 := (mul_le_mul (mul_le_mul_of_nonneg_right hp (abs_nonneg q)) he
        (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg hP.le (pow_nonneg c.lam_pos.le _)) (abs_nonneg q)))
    _ ≤ prefixBound c.P c.m 0 * |q| * c.lam ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hA
        (mul_nonneg (prefixBound_pos c.P_pos c.m 0).le (abs_nonneg q))
      linarith

noncomputable def fullLagBound (P m : ℝ) : ℝ := 5 * lagBound P m + 4 * prefixBound P m 0

theorem fullLagBound_pos {P} (hP : 0 < P) m : 0 < fullLagBound P m := by grind [fullLagBound, lagBound_pos, prefixBound_pos]

/-- A common explicit constant bounds the actual lag error and its first
parameter derivative on the full nonnegative pulse-time half-line. -/
theorem fullError_bounds_of_amplitude_bounds c
    (hwait : c.wait = 60 * log (1 / c.lam)) (hsmall : c.lam ≤ 1 / 120)
    {amp} {eta amp'} (ha : HasDerivAt amp amp' eta)
    (heta : |eta| ≤ 1) (hamp : |amp eta| ≤ 6 / 5) (hamp' : |amp'| ≤ 1)
    {y} (hy : 0 ≤ y) :
    |fullError c amp eta y| ≤ fullLagBound c.P c.m * c.lam ^ 2 ∧
      |deriv (fullError c amp · y) eta| ≤ fullLagBound c.P c.m * c.lam ^ 2 := by
  have hL := lagBound_pos c.P_pos c.m
  have hP := prefixBound_pos c.P_pos c.m 0
  have hq := parameterPolynomial_bound heta
  have hq' : |1 + 3 * eta ^ 2| ≤ 4 := by
    simpa [(parameterPolynomial_hasDerivAt eta).deriv] using parameterPolynomial_derivative_bound heta
  constructor
  · have hB : |pulseError c amp eta y| ≤ 4 * lagBound c.P c.m * c.lam ^ 2 := by
          apply (normalizedLag_error c hsmall amp heta hy).trans
          have ht : 2 + |amp eta| ≤ 4 := by linarith
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hL.le)
            (sq_nonneg c.lam)
          linarith
    have hA : |(prefixCoefficient c 0 * parameterPolynomial eta) * exp (-decay c * y)| ≤
        2 * prefixBound c.P c.m 0 * c.lam ^ 2 := by
      apply (initial_memory_bound c hwait hsmall _ hy).trans
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hP.le)
        (sq_nonneg c.lam)
      linarith
    rw [fullError_eq]
    refine (abs_add_le _ _).trans ((add_le_add hB hA).trans ?_)
    dsimp [fullLagBound]
    nlinarith only [sq_nonneg c.lam, hwait, hsmall, hL, hP, hB, hA]
  · rw [(fullError_eta_hasDerivAt c ha hy).deriv]
    have hB : |affineError c (1 + 3 * eta ^ 2) amp' y| ≤
        5 * lagBound c.P c.m * c.lam ^ 2 := by
      apply (affineLag_error c hsmall _ _ hy).trans
      have hs : |1 + 3 * eta ^ 2| + |amp'| ≤ 5 := by linarith
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hL.le)
        (sq_nonneg c.lam)
      linarith
    have hA : |(prefixCoefficient c 0 * (1 + 3 * eta ^ 2)) * exp (-decay c * y)| ≤
        4 * prefixBound c.P c.m 0 * c.lam ^ 2 := by
      apply (initial_memory_bound c hwait hsmall _ hy).trans
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hP.le)
        (sq_nonneg c.lam)
      linarith
    refine (abs_add_le _ _).trans ((add_le_add hB hA).trans_eq ?_)
    dsimp [fullLagBound]
    ring

end ActualPulse

end NavierStokes.PulseLag

end
