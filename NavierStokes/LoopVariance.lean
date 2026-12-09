module

public import NavierStokes.LoopMoments
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Tactic.FunProp.Elab
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real

@[expose] public section

/-!
# The actual exponential tilt variance

This file studies the integral normalizer and variance used by Lemma 6.1.
All moments below are Lebesgue integrals of the actual cosine exponential
family, not postulated properties of an abstract variance map.
-/

namespace NavierStokes.LoopVariance

noncomputable section

open MeasureTheory ProbabilityTheory Set
open SmoothLoop
open scoped Interval ContDiff Topology

def angleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

theorem mem_interior_integrableExpSet s :
    s ∈ interior (integrableExpSet cos angleMeasure) := by
  rw [(show integrableExpSet cos angleMeasure = univ by
      ext s
      simp [mem_univ, iff_true]
      exact (fun s ↦ (((continuous_exp.comp (continuous_const.mul continuous_cos)).intervalIntegrable
          0 (2 * Real.pi)).1 : Integrable (fun θ => exp (s * cos θ)) angleMeasure)) s), interior_univ]
  exact mem_univ s

/-- The angular exponential moments, including the normalizer at order zero. -/
def moment (n : ℕ) (s : ℝ) : ℝ :=
  (∫ θ, cos θ ^ n * exp (s * cos θ) ∂angleMeasure) / (2 * Real.pi)

theorem moment_eq_angularMean n s :
    moment n s = angularMean (fun θ => cos θ ^ n * exp (s * cos θ)) := by
  simp [moment, angularMean, angleMeasure,
    intervalIntegral.integral_of_le (le_of_lt two_pi_pos)]

theorem normalizer_eq_moment s : expNormalizer s = moment 0 s := by simp [moment_eq_angularMean, pow_zero, one_mul, expNormalizer]

theorem moment_zero_pos s : 0 < moment 0 s := by simp [← normalizer_eq_moment, expNormalizer_pos]

theorem moment_hasDerivAt n s :
    HasDerivAt (moment n) (moment (n + 1) s) s := (hasDerivAt_integral_pow_mul_exp_real (mem_interior_integrableExpSet s) n).div_const _

theorem normalizer_analyticAt s : AnalyticAt ℝ expNormalizer s := by
  rw [(funext normalizer_eq_moment : expNormalizer = moment 0)]
  exact (fun n s ↦ show AnalyticAt ℝ (moment n) s by
      rw [(show moment n = fun t => iteratedDeriv n (mgf cos angleMeasure) t / (2 * Real.pi) by
          funext t
          rw [iteratedDeriv_mgf (mem_interior_integrableExpSet t) n]
          rfl)]
      exact (analyticAt_iteratedDeriv_mgf (mem_interior_integrableExpSet s) n).div
        analyticAt_const period_ne_zero) 0 s

theorem normalizer_hasDerivAt s : HasDerivAt expNormalizer (moment 1 s) s := by
  rw [(funext normalizer_eq_moment : expNormalizer = moment 0)]
  exact moment_hasDerivAt 0 s

def weightedSquare (s c : ℝ) : ℝ :=
  angularMean (fun θ => (cos θ - c) ^ 2 * exp (s * cos θ))

def logSlope (s : ℝ) : ℝ := moment 1 s / moment 0 s

theorem logSlope_hasDerivAt s :
    HasDerivAt logSlope
      ((moment 2 s * moment 0 s - moment 1 s ^ 2) / moment 0 s ^ 2) s := by
  convert! (moment_hasDerivAt 1 s).div (moment_hasDerivAt 0 s) (ne_of_gt (moment_zero_pos s)) using 1
  ring

theorem logSlope_strictMono : StrictMono logSlope := by
  apply strictMono_of_hasDerivAt_pos logSlope_hasDerivAt
  intro s
  exact div_pos ((fun s ↦ show 0 < moment 2 s * moment 0 s - moment 1 s ^ 2 by
      have hp := mul_pos (moment_zero_pos s) ((fun c ↦ show 0 < weightedSquare s c by
          unfold weightedSquare angularMean
          apply div_pos _ two_pi_pos
          apply intervalIntegral.integral_pos two_pi_pos
          · exact (((continuous_cos.sub continuous_const).pow 2).mul
              (continuous_exp.comp (continuous_const.mul continuous_cos))).continuousOn
          · intro θ _
            exact mul_nonneg (sq_nonneg _) (le_of_lt (exp_pos _))
          · by_cases hc : c = 1
            · refine ⟨Real.pi, ⟨pi_pos.le, by linarith [pi_pos]⟩, ?_⟩
              rw [hc, cos_pi]
              positivity
            · refine ⟨0, ⟨le_rfl, two_pi_pos.le⟩, ?_⟩
              rw [cos_zero]
              apply mul_pos
              · exact sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hc))
              · exact exp_pos _) (logSlope s))
      rwa [(show moment 0 s * weightedSquare s (logSlope s) =
          moment 2 s * moment 0 s - moment 1 s ^ 2 by
          rw [(fun (s c : ℝ) ↦ show weightedSquare s c = moment 2 s - (2 * c) * moment 1 s + c ^ 2 * moment 0 s by
              have he : Continuous (fun θ => exp (s * cos θ)) :=
                continuous_exp.comp (continuous_const.mul continuous_cos)
              have h₁ : Continuous (fun θ => cos θ * exp (s * cos θ)) :=
                continuous_cos.mul he
              have h₂ : Continuous (fun θ => cos θ ^ 2 * exp (s * cos θ)) :=
                (continuous_cos.pow 2).mul he
              unfold weightedSquare
              rw [(show (fun θ => (cos θ - c) ^ 2 * exp (s * cos θ)) =
                  (fun θ => (cos θ ^ 2 * exp (s * cos θ) -
                    (2 * c) * (cos θ * exp (s * cos θ))) +
                    c ^ 2 * exp (s * cos θ)) by funext θ; ring), angularMean_add _ _ (h₂.fun_sub (continuous_const.fun_mul h₁)) (continuous_const.fun_mul he),
                angularMean_sub _ _ h₂ (continuous_const.fun_mul h₁), angularMean_const_mul,
                angularMean_const_mul, moment_eq_angularMean, moment_eq_angularMean, moment_eq_angularMean]
              simp [pow_one, pow_zero, one_mul])]
          unfold logSlope
          have hnz := ne_of_gt (moment_zero_pos s)
          field_simp; ring)] at hp) s) (sq_pos_of_pos (moment_zero_pos s))

/-- The variance of the normalized exponential density itself. The scaled
tilt variance is obtained by multiplication and the substitution `s=μp`. -/
def baseVariance (s : ℝ) : ℝ := expNormalizer (2 * s) / expNormalizer s ^ 2 - 1

attribute [local simp] expNormalizer_zero

theorem baseVariance_zero : baseVariance 0 = 0 := by
  simp [baseVariance]

theorem baseVariance_add_one_pos s : 0 < baseVariance s + 1 := by simp [baseVariance, div_pos, expNormalizer_pos, sq_pos_of_pos]

theorem baseVariance_analyticAt s : AnalyticAt ℝ baseVariance s := by
  apply AnalyticAt.sub _ analyticAt_const
  exact ((normalizer_analyticAt (2 * s)).comp (analyticAt_const.mul analyticAt_id)).div
    ((normalizer_analyticAt s).pow 2) (pow_ne_zero 2 (ne_of_gt (expNormalizer_pos s)))

theorem baseVariance_hasDerivAt s :
    HasDerivAt baseVariance (2 * (baseVariance s + 1) * (logSlope (2 * s) - logSlope s)) s := by
  convert! ((((normalizer_hasDerivAt (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).div
      ((normalizer_hasDerivAt s).pow 2) (pow_ne_zero 2 (ne_of_gt (expNormalizer_pos s)))).sub_const 1) using 1
  dsimp [baseVariance, logSlope]
  rw [normalizer_eq_moment, normalizer_eq_moment]
  have hnz := ne_of_gt (moment_zero_pos s)
  have hA := ne_of_gt (moment_zero_pos (2 * s))
  field_simp; ring

theorem baseVariance_deriv_pos {s} (hs : 0 < s) : 0 < deriv baseVariance s := by
  rw [(baseVariance_hasDerivAt s).deriv]
  exact mul_pos (mul_pos (by norm_num) (baseVariance_add_one_pos s)) (sub_pos.2 (logSlope_strictMono (show s < 2 * s by linarith)))

theorem baseVariance_strictMonoOn : StrictMonoOn baseVariance (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiff_iff_contDiffAt.2 (fun s => (baseVariance_analyticAt s).contDiffAt) : ContDiff ℝ (∞ : WithTop ℕ∞) baseVariance).continuous.continuousOn
  intro s hs
  rw [interior_Ici] at hs
  exact baseVariance_deriv_pos hs

theorem normalizer_even s : expNormalizer (-s) = expNormalizer s := by
  let f : ℝ → ℝ := fun θ => exp (s * cos θ)
  unfold expNormalizer angularMean
  rw [(show (fun θ => exp (-s * cos θ)) = fun θ => f (θ + Real.pi) by
      funext θ
      dsimp [f]
      rw [cos_add_pi]
      congr 1
      ring), intervalIntegral.integral_comp_add_right]
  simpa [zero_add, add_comm (2 * Real.pi) Real.pi] using
    congrArg (fun x => x / (2 * Real.pi)) ((show Function.Periodic f (2 * Real.pi) by
        intro θ
        dsimp [f]
        rw [cos_periodic θ]).intervalIntegral_add_eq Real.pi 0)

theorem baseVariance_even s : baseVariance (-s) = baseVariance s := by
  unfold baseVariance
  rw [show 2 * -s = -(2 * s) by ring, normalizer_even, normalizer_even]

theorem moment_one_at_zero : moment 1 0 = 0 := by simp [moment_eq_angularMean, pow_one, zero_mul, exp_zero, mul_one, angularMean_cos]

theorem logSlope_zero : logSlope 0 = 0 := by simp [logSlope, moment_one_at_zero, zero_div]

theorem logSlope_hasDerivAt_zero : HasDerivAt logSlope (1 / 2) 0 := by
  simpa [(show moment 0 0 = 1 by rw [← normalizer_eq_moment, expNormalizer_zero]), moment_one_at_zero, (show moment 2 0 = 1 / 2 by
      rw [moment_eq_angularMean]
      simpa [zero_mul, exp_zero, mul_one] using angularMean_cos_sq),
    mul_one, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_pow, div_one] using
    logSlope_hasDerivAt 0

theorem baseVariance_hasDerivAt_zero : HasDerivAt baseVariance 0 0 := by
  simpa [baseVariance_zero, mul_zero, logSlope_zero, sub_self] using baseVariance_hasDerivAt 0

/-- The second divided difference extends `R(s)/s²` analytically across zero. -/
def quadraticFactor : ℝ → ℝ := dslope (dslope baseVariance 0) 0

theorem quadraticFactor_zero : quadraticFactor 0 = 1 / 2 := by
  rw [quadraticFactor, dslope_same, (((baseVariance_analyticAt 0).hasFPowerSeriesAt).has_fpower_series_dslope_fslope.deriv)]
  change (FormalMultilinearSeries.ofScalars ℝ
    (fun n => iteratedDeriv n baseVariance 0 / (n.factorial : ℝ))).fslope.coeff 1 = 1 / 2
  rw [FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars,
    (show iteratedDeriv 2 baseVariance 0 = 1 by
        rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact (show HasDerivAt (deriv baseVariance) 1 0 by
            rw [(funext (fun s => (baseVariance_hasDerivAt s).deriv) : deriv baseVariance = fun s =>
                2 * (baseVariance s + 1) * (logSlope (2 * s) - logSlope s))]
            convert! (((baseVariance_hasDerivAt_zero.add_const 1).const_mul 2).mul
                (((show HasDerivAt logSlope (1 / 2) (2 * (0 : ℝ)) by simpa [mul_zero] using logSlope_hasDerivAt_zero).comp 0 ((hasDerivAt_id 0).const_mul 2)).sub
                  logSlope_hasDerivAt_zero)) using 1
            norm_num [Function.comp_def, baseVariance_zero, logSlope_zero]).deriv)]
  norm_num

theorem quadraticFactor_identity s : baseVariance s = s ^ 2 * quadraticFactor s := by
  have h₁ := sub_smul_dslope baseVariance (0 : ℝ) s
  have h₂ := sub_smul_dslope (dslope baseVariance 0) (0 : ℝ) s
  simp [sub_zero, smul_eq_mul, baseVariance_zero, dslope_same, baseVariance_hasDerivAt_zero.deriv] at h₁ h₂
  change baseVariance s = s ^ 2 * dslope (dslope baseVariance 0) 0 s
  linarith [congrArg (fun z => s * z) h₂]

theorem quadraticFactor_analyticAt s : AnalyticAt ℝ quadraticFactor s := by
  by_cases hs : s = 0
  · subst s
    obtain ⟨p, hp⟩ := baseVariance_analyticAt 0
    exact ⟨p.fslope.fslope,
      hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope⟩
  · have hq : AnalyticAt ℝ (fun t => baseVariance t / t ^ 2) s :=
      (baseVariance_analyticAt s).div (analyticAt_id.pow 2) (pow_ne_zero 2 hs)
    apply hq.congr
    filter_upwards [eventually_ne_nhds hs] with t ht
    rw [quadraticFactor_identity t]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)

theorem quadraticFactor_pos s : 0 < quadraticFactor s := by
  by_cases hs : s = 0
  · rw [hs, quadraticFactor_zero]
    norm_num
  · have h := (fun {s : ℝ} (hs : s ≠ 0) ↦ show 0 < baseVariance s by
      rcases lt_or_gt_of_ne hs with hA | hB
      · rw [← baseVariance_even s]
        simpa [baseVariance_zero] using (baseVariance_strictMonoOn (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
            (show -s ∈ Ici (0 : ℝ) from le_of_lt (neg_pos.2 hA)) (neg_pos.2 hA))
      · have h := baseVariance_strictMonoOn (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp)
          (show s ∈ Ici (0 : ℝ) from le_of_lt hB) hB
        simpa [baseVariance_zero] using h) hs
    rw [quadraticFactor_identity] at h
    exact pos_of_mul_pos_right h (sq_nonneg s)

/-- This signed square root is analytic even at the zero-variance point. -/
def signedRoot (s : ℝ) : ℝ := s * sqrt (quadraticFactor s)

theorem signedRoot_contDiff : ContDiff ℝ ω signedRoot := by
  apply contDiff_iff_contDiffAt.2
  intro s
  exact contDiffAt_id.mul ((quadraticFactor_analyticAt s).contDiffAt.sqrt
    (ne_of_gt (quadraticFactor_pos s)))

theorem signedRoot_sq s : signedRoot s ^ 2 = baseVariance s := by
  rw [signedRoot, mul_pow, sq_sqrt (le_of_lt (quadraticFactor_pos s)),
    quadraticFactor_identity]

theorem signedRoot_hasDerivAt_zero : HasDerivAt signedRoot (sqrt (1 / 2)) 0 := by
  unfold signedRoot
  simpa [id_eq, one_mul, zero_mul, add_zero, quadraticFactor_zero] using ((hasDerivAt_id (0 : ℝ)).fun_mul ((((quadraticFactor_analyticAt 0).contDiffAt.sqrt
      (ne_of_gt (quadraticFactor_pos 0))) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun s => sqrt (quadraticFactor s)) 0).differentiableAt (by simp)).hasDerivAt)

theorem normalizer_centered s :
    expNormalizer s = (∫ θ in -Real.pi..Real.pi, exp (s * cos θ)) / (2 * Real.pi) := by
  have hi := (show Function.Periodic (fun θ => exp (s * cos θ)) (2 * Real.pi) by
      intro θ
      dsimp
      rw [cos_periodic θ]).intervalIntegral_add_eq (-Real.pi) 0
  simp [(show -Real.pi + 2 * Real.pi = Real.pi by ring), zero_add] at hi
  unfold expNormalizer angularMean
  rw [hi]

def gaussianMass : ℝ := ∫ x, exp (-(2 / Real.pi ^ 2) * x ^ 2)

theorem gaussianCoefficient_pos : (0 : ℝ) < 2 / Real.pi ^ 2 := by simp [div_pos, sq_pos_of_pos, pi_pos]

theorem gaussianMass_pos : 0 < gaussianMass := by
  unfold gaussianMass
  rw [integral_gaussian]
  exact sqrt_pos.2 (div_pos pi_pos gaussianCoefficient_pos)

def growthConstant : ℝ := 2 * (2 * Real.pi) * exp (-1) / gaussianMass ^ 2

theorem signedRoot_deriv_pos s : 0 < deriv signedRoot s := by
  by_cases hs : s = 0
  · grind [signedRoot_hasDerivAt_zero.deriv, sqrt_pos]
  have hsq := ((signedRoot_contDiff.differentiable (by simp)) s).hasDerivAt.fun_pow 2
  rw [(funext signedRoot_sq : (signedRoot · ^ 2) = baseVariance)] at hsq
  have hid : deriv baseVariance s = 2 * signedRoot s * deriv signedRoot s := by
    simpa using hsq.deriv
  rcases lt_or_gt_of_ne hs with hA | hB
  · have hR := (fun {s : ℝ} (hs : s < 0) ↦ show deriv baseVariance s < 0 by
      rw [(baseVariance_hasDerivAt s).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (baseVariance_add_one_pos s))
        (sub_neg.2 (logSlope_strictMono (show 2 * s < s by linarith)))) hA
    have hS : signedRoot s < 0 :=
      mul_neg_of_neg_of_pos hA (sqrt_pos.2 (quadraticFactor_pos s))
    nlinarith
  · have hR := baseVariance_deriv_pos hB
    have hS : 0 < signedRoot s :=
      mul_pos hB (sqrt_pos.2 (quadraticFactor_pos s))
    nlinarith

theorem signedRoot_strictMono : StrictMono signedRoot :=
  strictMono_of_deriv_pos signedRoot_deriv_pos

theorem signedRoot_surjective : Function.Surjective signedRoot := by
  intro y
  obtain ⟨s, hs, hB⟩ := (fun B ↦ show ∃ s, 0 ≤ s ∧ B ≤ baseVariance s by
      let t := max 1 ((B + 1) / growthConstant)
      have ht : 1 ≤ t := le_max_left _ _
      have hBt : B + 1 ≤ growthConstant * t := (div_le_iff₀ ((show 0 < growthConstant by
            unfold growthConstant
            exact div_pos (mul_pos (mul_pos (by norm_num) two_pi_pos) (exp_pos _))
              (sq_pos_of_pos gaussianMass_pos)))).1 (le_max_right (1 : ℝ) ((B + 1) / growthConstant)) |>.trans_eq (mul_comm _ _)
      refine ⟨t ^ 2, sq_nonneg t, ?_⟩
      have hg := (fun t ht ↦ show growthConstant * t ≤ baseVariance (t ^ 2) + 1 by
          have hA : 0 < t := lt_of_lt_of_le (by norm_num) ht
          let U := exp (t ^ 2) * gaussianMass / ((2 * Real.pi) * t)
          let L := 2 * exp (2 * t ^ 2 - 1) / ((2 * Real.pi) * t)
          have hU : 0 < U := by
            have hC := gaussianMass_pos
            dsimp [U]
            positivity
          calc
            growthConstant * t = L / U ^ 2 := (show growthConstant * t = L / U ^ 2 by
                dsimp [growthConstant, L, U]
                rw [show 2 * t ^ 2 - 1 = (t ^ 2 + t ^ 2) + (-1) by ring,
                  exp_add, exp_add]
                have hI := ne_of_gt hA
                have hC := ne_of_gt gaussianMass_pos
                field_simp)
            _ ≤ L / expNormalizer (t ^ 2) ^ 2 :=
              div_le_div_of_nonneg_left (show 0 < L by dsimp [L]; positivity).le (sq_pos_of_pos (expNormalizer_pos _)) (pow_le_pow_left₀ (expNormalizer_pos _).le ((fun ht ↦ show expNormalizer (t ^ 2) ≤ exp (t ^ 2) * gaussianMass / ((2 * Real.pi) * t) by
                  have hp : -Real.pi ≤ Real.pi := by linarith [pi_pos]
                  have hD := intervalIntegral.integral_mono_on (μ := volume) hp ((continuous_exp.comp (continuous_const.mul continuous_cos) : Continuous (fun x => exp (t ^ 2 * cos x))).intervalIntegrable _ _)
                    ((continuous_const.fun_mul (show Continuous (fun x => exp (-(2 / Real.pi ^ 2) * (t * x) ^ 2)) by fun_prop)).intervalIntegrable _ _) (show ∀ x ∈ Icc (-Real.pi) Real.pi,
                      exp (t ^ 2 * cos x) ≤
                        exp (t ^ 2) * exp (-(2 / Real.pi ^ 2) * (t * x) ^ 2) by
                        intro x hx
                        rw [← exp_add]
                        apply exp_le_exp.2
                        convert! (mul_le_mul_of_nonneg_left (cos_le_one_sub_mul_cos_sq (abs_le.2 hx)) (sq_nonneg t)) using 1
                        ring)
                  rw [intervalIntegral.integral_const_mul] at hD
                  rw [normalizer_centered]
                  apply (div_le_div_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left (show (∫ x in -Real.pi..Real.pi, exp (-(2 / Real.pi ^ 2) * (t * x) ^ 2)) ≤
                      gaussianMass / t by
                      rw [← (show (∫ x, exp (-(2 / Real.pi ^ 2) * (t * x) ^ 2)) = gaussianMass / t by
                          calc
                            _ = |t⁻¹| * gaussianMass := by simpa only [smul_eq_mul, gaussianMass] using (Measure.integral_comp_mul_left
                                (fun x => exp (-(2 / Real.pi ^ 2) * x ^ 2)) t)
                            _ = gaussianMass / t := by rw [abs_of_pos (inv_pos.2 ht)]; ring), intervalIntegral.integral_of_le hp]
                      exact setIntegral_le_integral ((show Integrable (fun x => exp (-(2 / Real.pi ^ 2) * (t * x) ^ 2)) by exact (integrable_exp_neg_mul_sq gaussianCoefficient_pos).comp_mul_left' (ne_of_gt ht)))
                        (Filter.Eventually.of_forall (fun x => exp_nonneg _))) (exp_nonneg _))) two_pi_pos.le).trans_eq
                  ring) hA) 2 : expNormalizer (t ^ 2) ^ 2 ≤ U ^ 2)
            _ ≤ expNormalizer (2 * t ^ 2) / expNormalizer (t ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right ((show 2 * exp (2 * t ^ 2 - 1) / ((2 * Real.pi) * t) ≤ expNormalizer (2 * t ^ 2) by
                  have hA : 0 < t := lt_of_lt_of_le (by norm_num) ht
                  have hF : 0 < 1 / t := one_div_pos.2 hA
                  have hE : 1 / t ≤ Real.pi := le_trans ((div_le_one hA).2 ht : 1 / t ≤ 1) (by linarith [two_le_pi])
                  have hab : -(1 / t) ≤ 1 / t := by linarith
                  have he : Continuous (fun x => exp ((2 * t ^ 2) * cos x)) :=
                    continuous_exp.comp (continuous_const.mul continuous_cos)
                  have hD := intervalIntegral.integral_mono_on (μ := volume) hab
                    (continuous_const.intervalIntegrable _ _) (he.intervalIntegrable _ _) (show ∀ x ∈ Icc (-(1 / t)) (1 / t),
                      exp (2 * t ^ 2 - 1) ≤ exp ((2 * t ^ 2) * cos x) by
                        intro x hx
                        have hG : t * x ≤ 1 := by
                          simpa only [mul_one_div_cancel (ne_of_gt hA)] using (mul_le_mul_of_nonneg_left hx.2 hA.le)
                        have hH : -1 ≤ t * x := by
                          simpa only [mul_neg, mul_one_div_cancel (ne_of_gt hA)] using (mul_le_mul_of_nonneg_left hx.1 hA.le)
                        have hsq : (t * x) ^ 2 ≤ 1 := by
                          nlinarith [mul_nonneg (show 0 ≤ 1 - t * x by linarith)
                            (show 0 ≤ 1 + t * x by linarith)]
                        apply exp_le_exp.2
                        have hm := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := x)) (show 0 ≤ 2 * t ^ 2 by positivity)
                        linarith)
                  rw [intervalIntegral.integral_const] at hD
                  rw [normalizer_centered]
                  convert! div_le_div_of_nonneg_right (hD.trans (show (∫ x in -(1 / t)..(1 / t), exp ((2 * t ^ 2) * cos x)) ≤
                      ∫ x in -Real.pi..Real.pi, exp ((2 * t ^ 2) * cos x) by
                      exact intervalIntegral.integral_mono_interval (neg_le_neg hE) hab hE
                        (Filter.Eventually.of_forall (fun x => exp_nonneg _)) (he.intervalIntegrable _ _))) two_pi_pos.le using 1
                  simp only [smul_eq_mul]
                  ring))
                (sq_nonneg (expNormalizer (t ^ 2)))
            _ = baseVariance (t ^ 2) + 1 := by unfold baseVariance; ring) t ht
      linarith) (y ^ 2 + 1)
  have hS : 0 ≤ signedRoot s := mul_nonneg hs (sqrt_nonneg _)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -s ≤ s by linarith)
    signedRoot_contDiff.continuous.continuousOn (show y ∈ Icc (signedRoot (-s)) (signedRoot s) by
        rw [(fun s ↦ show signedRoot (-s) = -signedRoot s by
            simp only [signedRoot, (fun s ↦ show quadraticFactor (-s) = quadraticFactor s by
                by_cases hs : s = 0
                · simp [hs]
                · have h := baseVariance_even s
                  rw [quadraticFactor_identity (-s), quadraticFactor_identity s, neg_sq] at h
                  exact mul_left_cancel₀ (pow_ne_zero 2 hs) h), neg_mul])]
        exact abs_le.1 (show |y| ≤ signedRoot s by simpa only [abs_of_nonneg hS] using (sq_le_sq.1 (show y ^ 2 ≤ signedRoot s ^ 2 by rw [signedRoot_sq]; linarith))))
  exact ⟨x, hx⟩

def rootHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective signedRoot signedRoot_strictMono signedRoot_surjective).toHomeomorph

def inverseRoot : ℝ → ℝ := rootHomeomorph.symm

theorem inverseRoot_right s : signedRoot (inverseRoot s) = s :=
  rootHomeomorph.apply_symm_apply s

theorem inverseRoot_contDiff : ContDiff ℝ ω inverseRoot := by
  apply rootHomeomorph.contDiff_symm_deriv (fun s => ne_of_gt (signedRoot_deriv_pos s))
  · exact fun s => (signedRoot_contDiff.differentiable (by simp) s).hasDerivAt
  · exact signedRoot_contDiff

theorem inverseRoot_zero : inverseRoot 0 = 0 := by
  have inverseRoot_left (s : ℝ) : inverseRoot (signedRoot s) = s := rootHomeomorph.symm_apply_apply s
  simpa [(show signedRoot 0 = 0 by simp [signedRoot])] using inverseRoot_left 0

/-- An analytic divided difference of the actual inverse, which removes the
apparent `1/p` singularity in the parameter-dependent variance solve. -/
def inverseSlope : ℝ → ℝ := dslope inverseRoot 0

theorem inverseSlope_identity s : s * inverseSlope s = inverseRoot s := by
  simpa [sub_zero, smul_eq_mul, inverseRoot_zero, inverseSlope] using
    sub_smul_dslope inverseRoot (0 : ℝ) s

theorem inverseSlope_analyticAt s : AnalyticAt ℝ inverseSlope s := by
  by_cases hs : s = 0
  · subst s
    obtain ⟨p, hp⟩ := inverseRoot_contDiff.contDiffAt.analyticAt (x := (0 : ℝ))
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hq : AnalyticAt ℝ (fun t => inverseRoot t / t) s :=
      inverseRoot_contDiff.contDiffAt.analyticAt.div analyticAt_id hs
    apply hq.congr
    filter_upwards [eventually_ne_nhds hs] with t ht
    rw [← inverseSlope_identity t]
    exact mul_div_cancel_left₀ _ ht

theorem inverseSlope_contDiff : ContDiff ℝ ω inverseSlope := contDiff_iff_contDiffAt.2 (fun s => (inverseSlope_analyticAt s).contDiffAt)

def scaledRoot (d p μ : ℝ) : ℝ := d * μ * sqrt (quadraticFactor (μ * p))

def solveScale (d p r : ℝ) : ℝ := (r / d) * inverseSlope (p * (r / d))

theorem solveScale_spec d p r (hd : d ≠ 0) :
    scaledRoot d p (solveScale d p r) = r := by
  by_cases hp : p = 0
  · subst p
    simp [solveScale, zero_mul, (show inverseSlope 0 = 1 / sqrt (1 / 2) by
        rw [inverseSlope, dslope_same, (show deriv inverseRoot 0 = 1 / sqrt (1 / 2) by
            have hA := (show HasDerivAt signedRoot (sqrt (1 / 2)) (inverseRoot 0) by
                rw [inverseRoot_zero]
                exact signedRoot_hasDerivAt_zero).comp 0 ((inverseRoot_contDiff.differentiable (by simp) 0).hasDerivAt)
            rw [(funext inverseRoot_right : signedRoot ∘ inverseRoot = id)] at hA
            have hB := hA.unique (hasDerivAt_id 0)
            apply (eq_div_iff (ne_of_gt (sqrt_pos.2 (by norm_num)) : sqrt (1 / 2) ≠ 0)).2
            linarith)]), scaledRoot, mul_zero, quadraticFactor_zero]
    have hC : sqrt (1 / 2) ≠ 0 := ne_of_gt (sqrt_pos.2 (by norm_num))
    field_simp
  · apply mul_right_cancel₀ hp
    calc
      scaledRoot d p (solveScale d p r) * p =
          d * signedRoot (solveScale d p r * p) := by unfold scaledRoot signedRoot; ring
      _ = d * signedRoot (inverseRoot (p * (r / d))) := by rw [(fun (d p r : ℝ) ↦ show solveScale d p r * p = inverseRoot (p * (r / d)) by
          rw [← inverseSlope_identity]
          unfold solveScale
          ring)]
      _ = d * (p * (r / d)) := by rw [inverseRoot_right]
      _ = r * p := by field_simp

theorem scaledRoot_strictMono d p (hd : 0 < d) : StrictMono (scaledRoot d p) := by
  apply strictMono_of_hasDerivAt_pos ((fun (d p μ : ℝ) ↦ show HasDerivAt (scaledRoot d p) (d * deriv signedRoot (μ * p)) μ by
      by_cases hp : p = 0
      · subst p
        unfold scaledRoot
        simpa [mul_zero, signedRoot_hasDerivAt_zero.deriv, quadraticFactor_zero,
          id_eq, mul_one] using (((hasDerivAt_id μ).const_mul d).mul_const (sqrt (quadraticFactor 0)))
      · have heq : scaledRoot d p = fun x => (d / p) * signedRoot (x * p) := by
          funext x
          unfold scaledRoot signedRoot
          field_simp
        rw [heq]
        convert! ((((signedRoot_contDiff.differentiable (by simp) (μ * p)).hasDerivAt).comp μ
            ((hasDerivAt_id μ).mul_const p)).const_mul (d / p)) using 1
        field_simp) d p)
  intro μ
  exact mul_pos hd (signedRoot_deriv_pos _)

theorem scaledRoot_zero d p : scaledRoot d p 0 = 0 := by simp [scaledRoot]

theorem solveScale_smooth_family {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d p r : E → ℝ) (hd : ContDiff ℝ (∞ : WithTop ℕ∞) d)
    (hp : ContDiff ℝ (∞ : WithTop ℕ∞) p) (hr : ContDiff ℝ (∞ : WithTop ℕ∞) r)
    (hdne : ∀ x, d x ≠ 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => solveScale (d x) (p x) (r x)) := by
  have hA := hr.div hd hdne
  exact hA.mul ((inverseSlope_contDiff.of_le (by simp)).comp (hp.mul hA))

/-- The globally regular formula for the manuscript's scaled variance. -/
def tiltVariance (d p μ : ℝ) : ℝ := d ^ 2 * μ ^ 2 * quadraticFactor (μ * p)

theorem scaledRoot_sq d p μ : scaledRoot d p μ ^ 2 = tiltVariance d p μ := by
  unfold scaledRoot tiltVariance
  rw [mul_pow, mul_pow, sq_sqrt (quadraticFactor_pos _).le]

theorem solveScale_variance d p r (hd : d ≠ 0) :
    tiltVariance d p (solveScale d p r) = r ^ 2 := by
  rw [← scaledRoot_sq, solveScale_spec d p r hd]

theorem dslope_zero_analyticAt (f : ℝ → ℝ) (hf : ∀ s, AnalyticAt ℝ f s) s :
    AnalyticAt ℝ (dslope f 0) s := by
  by_cases hs : s = 0
  · subst s
    obtain ⟨p, hp⟩ := hf 0
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hq : AnalyticAt ℝ (fun t => (f t - f 0) / t) s :=
      ((hf s).sub analyticAt_const).div analyticAt_id hs
    apply hq.congr
    filter_upwards [eventually_ne_nhds hs] with t ht
    rw [dslope_of_ne f ht, slope_def_field, sub_zero]

def expDivided : ℝ → ℝ := dslope exp 0

def normalizerDivided : ℝ → ℝ := dslope expNormalizer 0

def regularizedDensitySlope (s θ : ℝ) : ℝ :=
  (cos θ * expDivided (s * cos θ) - normalizerDivided s) / expNormalizer s

/-- A formula with no transverse-stress denominator, equal to the
manuscript's extended family for all parameters. -/
def regularizedTilt (m d μ p θ : ℝ) : ℝ :=
  m + d * μ * regularizedDensitySlope (μ * p) θ

theorem extendedExpTilt_smooth_family {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m d μ p θ : E → ℝ)
    (hm : ContDiff ℝ (∞ : WithTop ℕ∞) m) (hd : ContDiff ℝ (∞ : WithTop ℕ∞) d)
    (hμ : ContDiff ℝ (∞ : WithTop ℕ∞) μ) (hp : ContDiff ℝ (∞ : WithTop ℕ∞) p)
    (hθ : ContDiff ℝ (∞ : WithTop ℕ∞) θ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => extendedExpTilt (m x) (d x) (μ x) (p x) (θ x)) := by
  rw [(show (fun x => extendedExpTilt (m x) (d x) (μ x) (p x) (θ x)) =
      (fun x => regularizedTilt (m x) (d x) (μ x) (p x) (θ x)) by
      funext x
      exact ((fun (m d μ p θ : ℝ) ↦ show regularizedTilt m d μ p θ = extendedExpTilt m d μ p θ by
          by_cases hp : p = 0
          · simp_all [extendedExpTilt, regularizedTilt, cosineTilt, regularizedDensitySlope, zero_mul, mul_one, sub_zero, div_one, expDivided, dslope_same, Real.deriv_exp, exp_zero, normalizerDivided, (normalizer_hasDerivAt 0).deriv, moment_one_at_zero, normalizer_hasDerivAt]
          · simp [extendedExpTilt, ite_eq_right hp, regularizedTilt, expTilt]
            rw [← (fun (s θ : ℝ) ↦ show s * regularizedDensitySlope s θ = normalizedExp s θ - 1 by
                have h₁ := sub_smul_dslope exp (0 : ℝ) (s * cos θ)
                have h₂ := sub_smul_dslope expNormalizer (0 : ℝ) s
                simp [sub_zero, smul_eq_mul, exp_zero, expNormalizer_zero] at h₁ h₂
                unfold regularizedDensitySlope normalizedExp
                have hnz := ne_of_gt (expNormalizer_pos s)
                field_simp
                dsimp [expDivided, normalizerDivided]
                linarith) (μ * p) θ]
            field_simp) _ _ _ _ _).symm)]
  exact hm.add ((hd.mul hμ).mul (((show ContDiff ℝ ω (fun x : ℝ × ℝ => regularizedDensitySlope x.1 x.2) by
      have hc : ContDiff ℝ ω (fun x : ℝ × ℝ => cos x.2) := contDiff_cos.comp contDiff_snd
      exact ((hc.mul ((contDiff_iff_contDiffAt.2 (fun s =>
          (dslope_zero_analyticAt exp (fun _ => analyticAt_rexp) s).contDiffAt) : ContDiff ℝ ω expDivided).comp (contDiff_fst.mul hc))).sub
        ((contDiff_iff_contDiffAt.2 (fun s =>
            (dslope_zero_analyticAt expNormalizer normalizer_analyticAt s).contDiffAt) : ContDiff ℝ ω normalizerDivided).comp contDiff_fst)).div ((contDiff_iff_contDiffAt.2 (fun s => (normalizer_analyticAt s).contDiffAt) : ContDiff ℝ ω expNormalizer).comp contDiff_fst)
          (fun x => ne_of_gt (expNormalizer_pos x.1))).of_le (by simp) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x : ℝ × ℝ => regularizedDensitySlope x.1 x.2)).comp ((hμ.mul hp).prodMk hθ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => (μ x * p x, θ x)))))

def solvedTilt (m d p r θ : ℝ) : ℝ := extendedExpTilt m d (solveScale d p r) p θ

theorem solvedTilt_periodic m d p r : Function.Periodic (solvedTilt m d p r) (2 * Real.pi) :=
  extendedExpTilt_periodic m d (solveScale d p r) p

theorem solvedTilt_mean m d p r : angularMean (solvedTilt m d p r) = m :=
  extendedExpTilt_mean m d (solveScale d p r) p

theorem solvedTilt_variance m d p r (hd : d ≠ 0) :
    angularMean (fun θ => (solvedTilt m d p r θ - m) ^ 2) = r ^ 2 := by
  unfold solvedTilt
  rw [← (fun (m d p μ : ℝ) ↦ show tiltVariance d p μ = angularMean (fun θ => (extendedExpTilt m d μ p θ - m) ^ 2) by
      by_cases hp : p = 0
      · subst p
        rw [(fun (d μ : ℝ) ↦ show tiltVariance d 0 μ = d ^ 2 * μ ^ 2 / 2 by
            simp [tiltVariance, mul_zero, quadraticFactor_zero]
            ring), extendedExpTilt_variance_zero]
      · simp [extendedExpTilt, ite_eq_right hp]
        rw [expTilt_variance, (fun (d p μ : ℝ) (hp : p ≠ 0) ↦ show tiltVariance d p μ = (d / p) ^ 2 * baseVariance (μ * p) by
            rw [quadraticFactor_identity]
            unfold tiltVariance
            field_simp) d p μ hp]
        rfl) m d p (solveScale d p r)]
  exact solveScale_variance d p r hd

theorem solvedTilt_projection p₁ m d p r (hd : 0 < d)
    (hmargin : 2 ≤ p₁ + p * m - d) :
    ∀ θ, 2 < p₁ + p * solvedTilt m d p r θ :=
  extendedExpTilt_projection_positive p₁ p m d (solveScale d p r) hd hmargin

/-- The solved exponential tilt is jointly C∞ in smooth mean/stress data,
angle, and prescribed signed square root of variance. This includes both
the `p=0` and `r=0` loci. -/
theorem solvedTilt_smooth_family {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m d p r θ : E → ℝ)
    (hm : ContDiff ℝ (∞ : WithTop ℕ∞) m) (hd : ContDiff ℝ (∞ : WithTop ℕ∞) d)
    (hp : ContDiff ℝ (∞ : WithTop ℕ∞) p) (hr : ContDiff ℝ (∞ : WithTop ℕ∞) r)
    (hθ : ContDiff ℝ (∞ : WithTop ℕ∞) θ) (hdne : ∀ x, d x ≠ 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => solvedTilt (m x) (d x) (p x) (r x) (θ x)) := extendedExpTilt_smooth_family m d (fun x => solveScale (d x) (p x) (r x)) p θ
    hm hd (solveScale_smooth_family d p r hd hp hr hdne) hp hθ

theorem solvedTilt_contDiff m d p r :
    ContDiff ℝ (∞ : WithTop ℕ∞) (solvedTilt m d p r) :=
  extendedExpTilt_contDiff m d (solveScale d p r) p

theorem solvedTilt_zero_target m d p θ : solvedTilt m d p 0 θ = m := by
  by_cases hp : p = 0 <;>
    simp [solvedTilt, solveScale, extendedExpTilt, hp, cosineTilt, expTilt,
      normalizedExp]

/-- Compact transverse-stress data have one amplitude that exceeds a
prescribed variance target everywhere, as required before choosing the
uniform cone margin in the manuscript. -/
theorem uniform_variance_amplitude {K} (hK : IsCompact K)
    d V (hd : 0 < d) (hV : 0 ≤ V) :
    ∃ M, 0 < M ∧ ∀ p ∈ K, V < tiltVariance d p M := by
  let f : ℝ → ℝ := fun p => solveScale d p (sqrt V)
  obtain ⟨B, hB⟩ := (hK.image (((show ContDiff ℝ ω (fun x : ℝ × ℝ => solveScale d x.1 x.2) by
        exact (contDiff_snd.div_const d).mul
          (inverseSlope_contDiff.comp (contDiff_fst.mul (contDiff_snd.div_const d))))).continuous.comp
      (continuous_id.prodMk continuous_const) : Continuous f)).bddAbove
  let M := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B (0 : ℝ)]
  refine ⟨M, hM, fun p hp => ?_⟩
  have hC : f p ≤ B := hB (mem_image_of_mem f hp)
  rw [← (show tiltVariance d p (f p) = V by rw [solveScale_variance d p _ (ne_of_gt hd), sq_sqrt hV])]
  exact (fun (d p : ℝ) (hd : 0 < d) ↦ show StrictMonoOn (tiltVariance d p) (Ici 0) by
      intro μ hμ ν hν hlt
      have hm := (scaledRoot_strictMono d p hd) hlt
      have hA : 0 ≤ scaledRoot d p μ := by
        rw [← scaledRoot_zero d p]
        exact (scaledRoot_strictMono d p hd).monotone hμ
      rw [← scaledRoot_sq, ← scaledRoot_sq]
      nlinarith only [hB, hp, hC, hd, hμ, hν, hlt, hm, hA]) d p hd ((fun (d p r : ℝ) (hd : 0 < d) (hr : 0 ≤ r) ↦ show 0 ≤ solveScale d p r by
          apply (scaledRoot_strictMono d p hd).le_iff_le.1
          rw [scaledRoot_zero, solveScale_spec d p r (ne_of_gt hd)]
          exact hr) d p _ hd (sqrt_nonneg _) : 0 ≤ f p) hM.le (show f p < M by dsimp [M]; linarith [le_max_left B (0 : ℝ)])

end

end NavierStokes.LoopVariance
