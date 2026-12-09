module

public import NavierStokes.R3.ComparisonSetup
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.ByCases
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
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Operations
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.FunProp.Elab
open Real

@[expose] public section

/-!
# The radial majorant of the cutoff commutator

The cancellation factor `min (‖z‖ / R) 1` makes the singular kernel belong to
`L^(4/3)` in three dimensions. The proof uses the layer-cake formula and the
volume of balls, so no principal-value integral occurs in this module.
-/


noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace NavierStokesR3.Comparison
open scoped ENNReal NNReal

open ProblemStatement

/-- The positive radial majorant after inserting the cutoff difference. -/
def radialCommutatorKernel (R : ℝ) (z : Space) : ℝ :=
  ‖z‖ ^ (-3 : ℝ) * min (‖z‖ / R) 1

theorem radialCommutatorKernel_nonneg {R} (hR : 0 < R) z :
    0 ≤ radialCommutatorKernel R z := by
  unfold radialCommutatorKernel
  positivity

theorem radialCommutatorKernel_measurable R :
    Measurable (radialCommutatorKernel R) := by
  unfold radialCommutatorKernel
  fun_prop

@[simp] theorem radialCommutatorKernel_zero R :
    radialCommutatorKernel R 0 = 0 := by
  simp [radialCommutatorKernel]

theorem levelset_measure_le_ball {f : Space → ℝ} {q t : ℝ}
    (hq : q < 0) (ht : 0 < t) (hf : ∀ z, f z ≤ ‖z‖ ^ q) :
    volume {z | t ≤ f z} ≤ volume (Metric.closedBall (0 : Space) (t ^ q⁻¹)) := by
  apply measure_mono
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (le_rpow_inv_iff_of_neg (show 0 < ‖z‖ by
      by_contra hn
      have := hz.trans (hf z)
      rw [(le_antisymm (not_lt.1 hn) (norm_nonneg _) : ‖z‖ = 0), zero_rpow hq.ne] at this
      exact (not_le_of_gt ht) this) ht hq).2 (hz.trans (hf z))

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem ball_measure_power (t q : ℝ) (ht : 0 < t) :
    volume (Metric.closedBall (0 : Space) (t ^ q)) =
      ENNReal.ofReal (t ^ (q * 3)) * volume (Metric.ball (0 : Space) 1) := by
  rw [Measure.addHaar_closedBall volume (0 : Space) (rpow_nonneg ht.le _)]
  congr 2
  simp [Space, NavierStokes.ProblemStatement.Space, finrank_euclideanSpace,
    Fintype.card_fin]
  rw [rpow_mul ht.le]
  exact (rpow_natCast (t ^ q) 3).symm

theorem kernel_power_scale {R} (hR : 0 < R) z :
    radialCommutatorKernel R z ^ (4 / 3 : ℝ) =
      R ^ (-4 : ℝ) * radialCommutatorKernel 1 (R⁻¹ • z) ^ (4 / 3 : ℝ) := by
  rw [(fun {R : ℝ} hR z ↦ show radialCommutatorKernel R z =
        R ^ (-3 : ℝ) * radialCommutatorKernel 1 (R⁻¹ • z) by
      simp only [radialCommutatorKernel, norm_smul, norm_eq_abs,
        abs_of_pos (inv_pos.2 hR), div_one]
      rw [mul_rpow (inv_nonneg.2 hR.le) (norm_nonneg z), inv_rpow hR.le]
      have hA : R ^ (-3 : ℝ) ≠ 0 := (rpow_pos_of_pos hR _).ne'
      simp only [div_eq_mul_inv]
      field_simp) hR, mul_rpow (rpow_nonneg hR.le _)
    (radialCommutatorKernel_nonneg (by norm_num) _), ← rpow_mul hR.le]
  norm_num

/-- The `4/3` power of the radial kernel is integrable. -/
theorem radialCommutatorKernel_power_integrable {R} (hR : 0 < R) :
    Integrable (fun z => radialCommutatorKernel R z ^ (4 / 3 : ℝ)) := by
  simpa [kernel_power_scale hR] using (((show Integrable (fun z => radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)) by
        let f : Space → ℝ := fun z => radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)
        have hm : Measurable f := (radialCommutatorKernel_measurable 1).pow_const _
        have hn : ∀ z, 0 ≤ f z := fun z =>
          rpow_nonneg (radialCommutatorKernel_nonneg (by norm_num) z) _
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        change HasFiniteIntegral f volume
        rw [hasFiniteIntegral_iff_enorm, lintegral_enorm_of_nonneg hn,
          lintegral_eq_lintegral_meas_le volume (Filter.Eventually.of_forall hn) hm.aemeasurable]
        calc
          (∫⁻ t in Ioi (0 : ℝ), volume {z | t ≤ f z}) ≤
              ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi 1, volume {z | t ≤ f z} :=
            lintegral_mono_set Ioi_subset_Ioc_union_Ioi
          _ ≤ (∫⁻ t in Ioc (0 : ℝ) 1, volume {z | t ≤ f z}) +
              ∫⁻ t in Ioi (1 : ℝ), volume {z | t ≤ f z} := lintegral_union_le _ _ _
          _ < ∞ := by
            apply ENNReal.add_lt_top.2
            constructor
            · calc
                (∫⁻ t in Ioc (0 : ℝ) 1, volume {z | t ≤ f z}) ≤
                    ∫⁻ t in Ioc (0 : ℝ) 1,
                      ENNReal.ofReal (t ^ (-(3 / 4) : ℝ)) *
                        volume (Metric.ball (0 : Space) 1) := by
                  apply setLIntegral_mono' measurableSet_Ioc
                  intro t ht
                  calc
                    volume {z | t ≤ f z} ≤
                        volume (Metric.closedBall (0 : Space) (t ^ ((-4 : ℝ)⁻¹))) :=
                      levelset_measure_le_ball (by norm_num) ht.1 (fun z ↦ show radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) ≤ ‖z‖ ^ (-4 : ℝ) by
                          calc
                            _ ≤ (‖z‖ ^ (-3 : ℝ)) ^ (4 / 3 : ℝ) :=
                              rpow_le_rpow (radialCommutatorKernel_nonneg (by norm_num) z)
                                ((show radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-3 : ℝ) by
                                    unfold radialCommutatorKernel
                                    exact mul_le_of_le_one_right (rpow_nonneg (norm_nonneg _) _) (min_le_right _ _))) (by norm_num)
                            _ = _ := by rw [← rpow_mul (norm_nonneg _)]; norm_num)
                    _ = _ := by
                      rw [ball_measure_power t _ ht.1]
                      norm_num
                _ < ∞ := by
                  rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
                  apply ENNReal.mul_lt_top _ measure_ball_lt_top
                  apply IntegrableOn.setLIntegral_lt_top
                  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
                  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
            · calc
                (∫⁻ t in Ioi (1 : ℝ), volume {z | t ≤ f z}) ≤
                    ∫⁻ t in Ioi (1 : ℝ),
                      ENNReal.ofReal (t ^ (-(9 / 8) : ℝ)) *
                        volume (Metric.ball (0 : Space) 1) := by
                  apply setLIntegral_mono' measurableSet_Ioi
                  intro t ht
                  have ht0 : 0 < t := zero_lt_one.trans ht
                  calc
                    volume {z | t ≤ f z} ≤
                        volume (Metric.closedBall (0 : Space) (t ^ ((-(8 / 3) : ℝ)⁻¹))) :=
                      levelset_measure_le_ball (by norm_num) ht0 (fun z ↦ show radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) ≤ ‖z‖ ^ (-(8 / 3) : ℝ) by
                          calc
                            _ ≤ (‖z‖ ^ (-2 : ℝ)) ^ (4 / 3 : ℝ) :=
                              rpow_le_rpow (radialCommutatorKernel_nonneg (by norm_num) z)
                                ((show radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-2 : ℝ) by
                                    by_cases hz : z = 0
                                    · simp [hz]
                                    calc
                                      radialCommutatorKernel 1 z ≤ ‖z‖ ^ (-3 : ℝ) * ‖z‖ := by
                                        unfold radialCommutatorKernel
                                        gcongr
                                        simp
                                      _ = ‖z‖ ^ (-2 : ℝ) := by
                                        calc
                                          _ = ‖z‖ ^ (-3 : ℝ) * ‖z‖ ^ (1 : ℝ) := by rw [rpow_one]
                                          _ = _ := by rw [← rpow_add (norm_pos_iff.2 hz : 0 < ‖z‖)]; norm_num)) (by norm_num)
                            _ = _ := by rw [← rpow_mul (norm_nonneg _)]; norm_num)
                    _ = _ := by
                      rw [ball_measure_power t _ ht0]
                      norm_num
                _ < ∞ := by
                  rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
                  exact ENNReal.mul_lt_top
                    (IntegrableOn.setLIntegral_lt_top
                      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one))
                    measure_ball_lt_top).comp_smul (inv_ne_zero hR.ne')).const_mul
      (R ^ (-4 : ℝ)))

/-- The actual cancellation kernel belongs to `L^(4/3)`. -/
theorem radialCommutatorKernel_memLp {R} (hR : 0 < R) :
    MemLp (radialCommutatorKernel R) (4 / 3 : ℝ≥0∞) volume := by
  apply (integrable_norm_rpow_iff
    (radialCommutatorKernel_measurable R).aestronglyMeasurable
    (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne).1
  simpa [ENNReal.toReal_div, ENNReal.toReal_ofNat, norm_eq_abs,
    abs_of_nonneg (radialCommutatorKernel_nonneg hR _)] using
    radialCommutatorKernel_power_integrable hR

theorem kernel_power_integral_scale {R} (hR : 0 < R) :
    (∫ z, radialCommutatorKernel R z ^ (4 / 3 : ℝ)) =
      R ^ (-1 : ℝ) * ∫ z, radialCommutatorKernel 1 z ^ (4 / 3 : ℝ) := by
  simp_rw [kernel_power_scale hR]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)) hR.le]
  simp only [Space, NavierStokes.ProblemStatement.Space, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, ← mul_assoc, (show R ^ (-4 : ℝ) * R ^ (3 : ℕ) = R ^ (-1 : ℝ) by
        calc
          _ = R ^ (-4 : ℝ) * R ^ (3 : ℝ) := congrArg (R ^ (-4 : ℝ) * ·) (rpow_natCast R 3).symm
          _ = R ^ ((-4 : ℝ) + 3) := (rpow_add hR _ _).symm
          _ = _ := by norm_num)]

theorem kernel_lpNorm_formula {R} (hR : 0 < R) :
    comparisonLpNorm (4 / 3) (radialCommutatorKernel R) =
      (∫ z, radialCommutatorKernel R z ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  unfold comparisonLpNorm
  rw [(radialCommutatorKernel_memLp hR).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne]
  rw [(show (4 / 3 : ℝ≥0∞).toReal = (4 / 3 : ℝ) by norm_num)]
  rw [(show (4 / 3 : ℝ)⁻¹ = (3 / 4 : ℝ) by norm_num)]
  rw [(show (fun z => ‖radialCommutatorKernel R z‖ ^ (4 / 3 : ℝ)) =
      (fun z => radialCommutatorKernel R z ^ (4 / 3 : ℝ)) by
      funext z
      rw [norm_eq_abs, abs_of_nonneg (radialCommutatorKernel_nonneg hR z)]), ENNReal.toReal_ofReal (rpow_nonneg (integral_nonneg fun z => rpow_nonneg (radialCommutatorKernel_nonneg hR z) _ : 0 ≤ ∫ z, radialCommutatorKernel R z ^ (4 / 3 : ℝ)) _)]

/-- The norm has exactly the scale required by the cutoff commutator. -/
theorem radialCommutatorKernel_lpNorm_scale {R} (hR : 0 < R) :
    comparisonLpNorm (4 / 3) (radialCommutatorKernel R) =
      comparisonLpNorm (4 / 3) (radialCommutatorKernel 1) * R ^ (-(3 / 4) : ℝ) := by
  rw [kernel_lpNorm_formula hR, kernel_lpNorm_formula zero_lt_one,
    kernel_power_integral_scale hR,
    mul_rpow (rpow_nonneg hR.le _) (integral_nonneg fun z =>
        rpow_nonneg (radialCommutatorKernel_nonneg zero_lt_one z) _ : 0 ≤ ∫ z, radialCommutatorKernel 1 z ^ (4 / 3 : ℝ)), ← rpow_mul hR.le]
  norm_num ; ring

end NavierStokesR3.Comparison
