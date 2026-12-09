module

public import Euler.ClosedTranslationGraph
public import Euler.GaussianCylinderHeat
public import Aesop.BuiltinRules
public import Batteries.Logic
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Real

@[expose] public section

/-! A genuine one-derivative Gaussian smoothing estimate for cylinder L² fields. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory InnerProductSpace EulerLiftedGradientSpace
  EulerPressureSpatialRegularity EulerLiftedWeakDerivative EulerCylinderMollifier
  EulerClosedTranslationGraph EulerSpatialSobolevInverse EulerCylinderCoordinates
open scoped ENNReal NNReal Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Multiplying the isometric orbit by an L¹ scalar kernel gives a Bochner integrable field. -/
theorem kernelOrbit_integrable a f
    (k : ℝ → ℝ) (hk : Integrable k) : Integrable (fun x => k x • lineOrbit period a f x) := by
  apply (hk.norm.mul_const ‖f‖).mono'
    (hk.1.smul (lineOrbit_continuous period a f).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖k x • lineOrbit period a f x‖ ≤ ‖k x‖ * ‖f‖
  rw [norm_smul, lineOrbit_norm]

/-- The first absolute moment of a centered Gaussian. -/
def gaussianAbsMoment (v : ℝ≥0) : ℝ := ∫ x, |x| ∂gaussianReal 0 v

theorem gaussianAbsMoment_nonneg v : 0 ≤ gaussianAbsMoment v :=
  integral_nonneg (abs_nonneg ·)

theorem gaussianId_integrable v : Integrable (fun x => x) (gaussianReal 0 v) := (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := 0) (v := v) 1)

theorem gaussianMomentOrbit_integrable a v f :
    Integrable (fun x => x • lineOrbit period a f x) (gaussianReal 0 v) := by
  apply ((gaussianId_integrable v).norm.mul_const ‖f‖).mono'
    ((gaussianId_integrable v).1.smul (lineOrbit_continuous period a f).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖x • lineOrbit period a f x‖ ≤ ‖x‖ * ‖f‖
  rw [norm_smul, lineOrbit_norm]

/-- The bounded candidate generator after Gaussian smoothing. -/
def lineHeatDerivative (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  (v : ℝ)⁻¹ • ∫ x, x • lineOrbit period a f x ∂gaussianReal 0 v

theorem lineHeatDerivative_norm_le a v f :
    ‖lineHeatDerivative period a v f‖ ≤ (v : ℝ)⁻¹ * gaussianAbsMoment v * ‖f‖ := by
  rw [lineHeatDerivative, norm_smul, norm_of_nonneg (inv_nonneg.2 v.coe_nonneg)]
  exact (mul_le_mul_of_nonneg_left (show ‖∫ x, x • lineOrbit period a f x ∂gaussianReal 0 v‖ ≤ gaussianAbsMoment v * ‖f‖ by
      simpa only [integral_mul_const, norm_eq_abs, gaussianAbsMoment] using (norm_integral_le_of_norm_le
          ((gaussianId_integrable v).norm.mul_const ‖f‖)
          (f := fun x => x • lineOrbit period a f x)
          (Filter.Eventually.of_forall (fun x => by simp only [norm_smul, lineOrbit_norm]; exact le_rfl)))) (inv_nonneg.2 v.coe_nonneg)).trans_eq (mul_assoc ..).symm

/-- The true parabolic one-derivative bound, with inverse square root of variance. -/
theorem lineHeatDerivative_smoothing_bound a {v} (hv : 0 < v) f :
    ‖lineHeatDerivative period a v f‖ ≤
      (gaussianAbsMoment 1 / sqrt (v : ℝ)) * ‖f‖ := by
  have hvR : 0 < (v : ℝ) := NNReal.coe_pos.2 hv
  have hs : sqrt (v : ℝ) ≠ 0 := (sqrt_pos.2 hvR).ne'
  have hA : (v : ℝ) ≠ 0 := hvR.ne'
  simpa [(show (v : ℝ)⁻¹ * gaussianAbsMoment v = gaussianAbsMoment 1 / sqrt (v : ℝ) by
      rw [(fun v ↦ show gaussianAbsMoment v = sqrt (v : ℝ) * gaussianAbsMoment 1 by
          rw [gaussianAbsMoment, ← (show Measure.map (Real.sqrt (v : ℝ) * ·) (gaussianReal 0 1) = gaussianReal 0 v by
              convert (gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (sqrt (v : ℝ))) using 2
              · simp
              · ext
                simp [sq_sqrt v.coe_nonneg]), integral_map_of_stronglyMeasurable (by fun_prop) continuous_abs.stronglyMeasurable]
          simp_rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
          rw [integral_const_mul]
          rfl)]
      field_simp
      rw [sq_sqrt v.coe_nonneg])] using lineHeatDerivative_norm_le period a v f

/-- Strong derivatives commute with Gaussian averaging. -/
theorem lineHeat_strongDerivative a b v f g
    (hD : HasDerivAt (lineOrbit period b f) g 0) :
    HasDerivAt (lineOrbit period b (lineHeat period a v f)) (lineHeat period a v g) 0 := by
  have h := (lineHeatOperator period a v).hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt (fun t => lineHeatOperator period a v (lineOrbit period b f t))
    (lineHeatOperator period a v g) 0 at h
  rw [(show (fun t => lineHeatOperator period a v (lineOrbit period b f t)) =
      lineOrbit period b (lineHeat period a v f) by
      funext t
      exact (lineHeat_translation period a v (translationPath period b t) f).symm)] at h
  exact h

/-- Gaussian integration by parts identifies the averaged strong derivative with the bounded moment operator. -/
theorem lineHeat_derivative_identity a {v} (hv : v ≠ 0)
    f g (hD : HasDerivAt (lineOrbit period a f) g 0) :
    lineHeat period a v g = lineHeatDerivative period a v f := by
  have gaussianMomentKernel_integrable :
   Integrable (fun x => (x / (v : ℝ)) * gaussianPDFReal 0 v x) := by
    by_cases hv : v = 0
    · subst v
      simp
    have hA : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    convert! ((integrable_mul_exp_neg_mul_sq (by positivity : 0 < (2*(v : ℝ))⁻¹)).const_mul
        ((sqrt (2*Real.pi*(v : ℝ)))⁻¹ / (v : ℝ))) using 1
    ext x
    simp only [gaussianPDFReal, sub_zero]
    rw [(show -(x ^ 2) / (2*(v : ℝ)) = -(2*(v : ℝ))⁻¹ * x ^ 2 by ring)]
    ring
  rw [lineHeat, integral_gaussianReal_eq_integral_smul hv]
  change (∫ x, gaussianPDFReal 0 v x • lineOrbit period a g x) = _
  rw [show (∫ x, gaussianPDFReal 0 v x • lineOrbit period a g x) =
      -(∫ x, (-(x/(v : ℝ)) * gaussianPDFReal 0 v x) • lineOrbit period a f x) from (integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
          (L := ContinuousLinearMap.lsmul ℝ ℝ)
          (fun x _ => (fun v x ↦ show HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x by
              convert! (((((hasDerivAt_id x).pow 2).neg.div_const (2*(v : ℝ))).exp).const_mul
                  (sqrt (2*Real.pi*(v : ℝ)))⁻¹) using 1
              · ext y
                simp [gaussianPDFReal]
              · simp only [gaussianPDFReal, sub_zero, Pi.neg_apply, Pi.pow_apply, id_eq,
                  Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
                ring) v x)
          (fun x _ => translation_hasDerivAt_all period a f g hD x) (kernelOrbit_integrable period a g (gaussianPDFReal 0 v) (integrable_gaussianPDFReal 0 v)) (kernelOrbit_integrable period a f
              (fun x => -(x/(v : ℝ)) * gaussianPDFReal 0 v x) ((gaussianMomentKernel_integrable).neg.congr
                (Filter.Eventually.of_forall (fun x => by simp only [Pi.neg_apply]; ring)))) (kernelOrbit_integrable period a f (gaussianPDFReal 0 v) (integrable_gaussianPDFReal 0 v)))]
  rw [lineHeatDerivative, integral_gaussianReal_eq_integral_smul hv, ← integral_smul, ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change -((-(x / (v : ℝ)) * gaussianPDFReal 0 v x) • lineOrbit period a f x) =
    (v : ℝ)⁻¹ • (gaussianPDFReal 0 v x • (x • lineOrbit period a f x))
  rw [← neg_smul]
  simp only [smul_smul]
  congr 1
  ring

end EulerGaussianCylinderHeat
