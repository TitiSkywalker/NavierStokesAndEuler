module

public import Euler.LpCompactTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.LpDominatedConvergence

@[expose] public section

/-! Expanding ordinary-space cutoffs and their actual first derivative controls. -/

noncomputable section

namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerNoncompactTransport Filter
open scoped ContDiff Topology

def cutoff (n : ℕ) (x : Space) : ℝ := spatialBump (cutoffScale n • x)

theorem cutoff_smooth n : ContDiff ℝ ∞ (cutoff n) :=
  spatialBump.contDiff.comp (contDiff_id.const_smul (cutoffScale n))

theorem cutoff_compact n : HasCompactSupport (cutoff n) :=
  spatialBump.hasCompactSupport.comp_smul (cutoffScale_pos n).ne'

theorem cutoff_bounds n x : 0 ≤ cutoff n x ∧ cutoff n x ≤ 1 :=
  ⟨spatialBump.nonneg, spatialBump.le_one⟩

theorem cutoff_sub_one_norm n x : ‖cutoff n x - 1‖ ≤ 1 := by grind [Real.norm_eq_abs, abs_le, cutoff_bounds]

theorem cutoff_tendsto x : Tendsto (cutoff · x) atTop (𝓝 1) := by
  simpa [cutoff, zero_smul, (spatialBump.one_of_mem_closedBall (by simp [spatialBump]) : spatialBump (0 : Space) = 1), Function.comp_def] using (spatialBump.continuous.continuousAt.tendsto.comp (cutoffScale_tendsto.smul_const x))

theorem cutoff_derivative_bound : ∃ M, 0 ≤ M ∧
    ∀ n x, ‖fderiv ℝ (cutoff n) x‖ ≤ M * cutoffScale n := by
  have hs : ContDiff ℝ ∞ (spatialBump : Space → ℝ) := spatialBump.contDiff
  obtain ⟨M, hM⟩ := (spatialBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hs.fderiv_right (m := ∞) (by simp)).continuous
  refine ⟨M, ((norm_nonneg _).trans (hM 0) : 0 ≤ M), ?_⟩
  intro n x
  have hA := ((hs.differentiable (by simp)) (cutoffScale n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (cutoffScale n))
  change HasFDerivAt (cutoff n)
    ((fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)).comp
      (cutoffScale n • ContinuousLinearMap.id ℝ Space)) x at hA
  rw [hA.fderiv]
  calc
    _ ≤ ‖fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)‖ *
        ‖cutoffScale n • ContinuousLinearMap.id ℝ Space‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (spatialBump : Space → ℝ) (cutoffScale n • x)‖ * cutoffScale n := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n), ContinuousLinearMap.norm_id, mul_one]
    _ ≤ M * cutoffScale n := mul_le_mul_of_nonneg_right (hM _) (cutoffScale_pos n).le

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cutoffField (f : Space → V) (n : ℕ) (x : Space) : V := cutoff n x • f x

theorem cutoffField_smooth (f : Space → V) (hf : ContDiff ℝ ∞ f) n :
    ContDiff ℝ ∞ (cutoffField f n) := (cutoff_smooth n).smul hf

theorem cutoffField_compact (f : Space → V) n : HasCompactSupport (cutoffField f n) :=
  (cutoff_compact n).smul_right

theorem cutoffField_fderiv (f : Space → V) (hf : ContDiff ℝ ∞ f) n x :
    fderiv ℝ (cutoffField f n) x = cutoff n x • fderiv ℝ f x +
      (fderiv ℝ (cutoff n) x).smulRight (f x) :=
  fderiv_fun_smul ((cutoff_smooth n).differentiable (by simp) x) (hf.differentiable (by simp) x)

theorem cutoffField_tendsto (f : Space → V) x :
    Tendsto (cutoffField f · x) atTop (𝓝 (f x)) := by
  simpa [one_smul, cutoffField] using (cutoff_tendsto x).smul_const (f x)

theorem cutoffField_fderiv_tendsto (f : Space → V) (hf : ContDiff ℝ ∞ f) x :
    Tendsto (fun n => fderiv ℝ (cutoffField f n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  simp_rw [cutoffField_fderiv f hf]
  simpa [one_smul, add_zero] using ((cutoff_tendsto x).smul_const (fderiv ℝ f x)).add (show Tendsto (fun n => (fderiv ℝ (cutoff n) x).smulRight (f x)) atTop (𝓝 0) by
      simpa [ContinuousLinearMap.zero_smulRight, Function.comp_def] using (show Continuous (fun L => L.smulRight (f x)) by fun_prop).continuousAt.tendsto.comp
        ((show Tendsto (fun n => fderiv ℝ (cutoff n) x) atTop (𝓝 0) by
            obtain ⟨M, _, hM⟩ := cutoff_derivative_bound
            apply squeeze_zero_norm (hM · x)
            simpa [mul_zero] using cutoffScale_tendsto.const_mul M)))

end EulerLpTranslation
