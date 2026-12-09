module

public import Euler.GaussianHeatTotal
public import Aesop.BuiltinRules
public import Batteries.Logic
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ParametricIntegral
open Real

@[expose] public section

/-! The Gaussian variance generator is one half of the genuine squared translation derivative. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerClosedTranslationGraph
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A continuous real-parameter extension of the Gaussian average, constant for negative variance. -/
def realLineHeat (a : LiftTangent) (t : ℝ) (f : LiftL2 period) : LiftL2 period :=
  ∫ x, lineOrbit period a f (sqrt t * x) ∂gaussianReal 0 1

theorem realLineHeat_eq a {t} ht f :
    realLineHeat period a t f = lineHeat period a ⟨t, ht⟩ f :=
  (lineHeat_eq_standardGaussian period a ⟨t, ht⟩ f).symm

@[simp] theorem realLineHeat_zero a f : realLineHeat period a 0 f = f := by
  rw [realLineHeat_eq period a le_rfl]
  exact lineHeat_zero period a f

/-- Differentiation of the Gaussian average at positive variance is justified by an integrable first moment. -/
theorem realLineHeat_hasDerivAt_moment a f g
    (hD : HasDerivAt (lineOrbit period a f) g 0) {t} (ht : 0 < t) :
    HasDerivAt (realLineHeat period a · f)
      (∫ x, (x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x) ∂gaussianReal 0 1) t := by
  let F : ℝ → ℝ → LiftL2 period := fun s x => lineOrbit period a f (sqrt s * x)
  let F' : ℝ → ℝ → LiftL2 period := fun s x => (x / (2 * sqrt s)) • lineOrbit period a g (sqrt s * x)
  let B : ℝ → ℝ := fun x => (‖x‖ / (2 * sqrt (t/2))) * ‖g‖
  have hA : 0 < t/2 := by linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := B) (Ioi_mem_nhds (by linarith : t/2 < t))
      (Filter.Eventually.of_forall (fun s =>
        ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
      (Integrable.of_bound ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          ‖f‖ (Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f _).le)) : Integrable (F t) (gaussianReal 0 1))
      (((continuous_id.div_const (2 * sqrt t)).smul
        ((lineOrbit_continuous period a g).comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall (show ∀ x s, s ∈ Set.Ioi (t/2) → ‖F' s x‖ ≤ B x by
          intro x s hs
          dsimp [F']
          rw [norm_smul, lineOrbit_norm, norm_eq_abs, abs_div,
            abs_of_pos (mul_pos (by norm_num) (sqrt_pos.2 (hA.trans hs : 0 < s)))]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (abs_nonneg x)
              (mul_pos (by norm_num) (sqrt_pos.2 hA))
              (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs.le) (by norm_num))) (norm_nonneg g))) (((gaussianId_integrable 1).norm.div_const (2 * sqrt (t/2))).mul_const ‖g‖ : Integrable B (gaussianReal 0 1)) (Filter.Eventually.of_forall (fun (x s : ℝ) hs ↦ (((fun a (f g : LiftL2 period)
          (hD : HasDerivAt (lineOrbit period a f) g 0) (x t : ℝ) (ht : 0 < t) ↦ show HasDerivAt (fun s => lineOrbit period a f (sqrt s * x))
            ((x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x)) t by
            have hs := (hasDerivAt_sqrt ht.ne').mul_const x
            convert! ((translation_hasDerivAt_all period a f g hD (sqrt t * x)).scomp t hs) using 1
            change (x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x) =
              (1 / (2 * sqrt t) * x) • lineOrbit period a g (sqrt t * x)
            congr 1
            ring) a f g hD x s (hA.trans hs)) : HasDerivAt (F · x) (F' s x) s)))).2

/-- Gaussian scaling rewrites the variance derivative as one half of the averaged orbit derivative. -/
theorem varianceMoment_eq_half_derivative a {t : ℝ} (ht : 0 < t) g :
    (∫ x, (x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x) ∂gaussianReal 0 1) =
      (1/2 : ℝ) • lineHeatDerivative period a ⟨t, ht.le⟩ g := by
  have hs : sqrt t ≠ 0 := (sqrt_pos.2 ht).ne'
  change (∫ x, (x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x) ∂gaussianReal 0 1) =
    (1/2 : ℝ) • (t⁻¹ • ∫ x, x • lineOrbit period a g x ∂gaussianReal 0 ⟨t, ht.le⟩)
  rw [← (show Measure.map (Real.sqrt t * ·) (gaussianReal 0 1) = gaussianReal 0 ⟨t, ht.le⟩ by
      have h := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (sqrt t)
      rw [mul_zero, (show NNReal.mk (sqrt t ^ 2) (sq_nonneg _) * 1 = (⟨t, ht.le⟩ : ℝ≥0) by
          apply Subtype.ext
          change sqrt t ^ 2 * 1 = t
          rw [mul_one, sq_sqrt ht.le])] at h
      exact h), (integral_map_of_stronglyMeasurable
      (μ := gaussianReal 0 1) (φ := fun x => sqrt t * x)
      (f := fun x => x • lineOrbit period a g x) (by fun_prop)
      ((continuous_id.smul (lineOrbit_continuous period a g)).stronglyMeasurable)), ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (x / (2 * sqrt t)) • lineOrbit period a g (sqrt t * x) =
    (1/2 : ℝ) • t⁻¹ • (sqrt t * x) • lineOrbit period a g (sqrt t * x)
  simp [smul_smul]
  congr 1
  field_simp
  rw [sq_sqrt ht.le]

/-- At every positive variance, the generator is one half of the genuine second translation derivative. -/
theorem realLineHeat_generator_pos a f g h
    (hD : HasDerivAt (lineOrbit period a f) g 0)
    (hDD : HasDerivAt (lineOrbit period a g) h 0) {t} (ht : 0 < t) :
    HasDerivAt (realLineHeat period a · f) ((1/2 : ℝ) • realLineHeat period a t h) t := by
  have hd := realLineHeat_hasDerivAt_moment period a f g hD ht
  rw [varianceMoment_eq_half_derivative period a ht g,
    ← lineHeat_derivative_identity period a (show (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 by intro hz; have hzR := congrArg (fun z : ℝ≥0 => (z : ℝ)) hz; exact ht.ne' hzR) g h hDD,
    ← realLineHeat_eq period a ht.le h] at hd
  exact hd

end EulerGaussianCylinderHeat
