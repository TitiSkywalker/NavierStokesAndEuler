module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.Distributions.Gaussian.Real
open Filter

@[expose] public section

/-! Gaussian heat averaging in the genuine cylinder L² translation representation. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerCylinderMollifier EulerSpatialSobolevInverse
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual one-parameter cylinder translation orbit. -/
def lineOrbit (a : LiftTangent) (f : LiftL2 period) (x : ℝ) : LiftL2 period :=
  translation period (translationPath period a x) f

theorem lineOrbit_continuous a f :
    Continuous (lineOrbit period a f) :=
  (translation_continuous period f).comp (translationPath_continuous period a)

@[simp] theorem lineOrbit_norm a f x :
    ‖lineOrbit period a f x‖ = ‖f‖ := translation_norm period _ f

@[simp] theorem lineOrbit_zero a f : lineOrbit period a f 0 = f := by
  rw [lineOrbit, translationPath_zero, translation_zero]

theorem lineOrbit_integrable a f (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (lineOrbit period a f) μ :=
  Integrable.of_bound (lineOrbit_continuous period a f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (fun x => (lineOrbit_norm period a f x).le))

/-- Gaussian averaging with variance v along a cylinder direction. -/
def lineHeat (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  ∫ x, lineOrbit period a f x ∂gaussianReal 0 v

@[simp] theorem lineHeat_zero a f : lineHeat period a 0 f = f := by
  simp [lineHeat]

/-- Gaussian averaging is contractive, including variance zero. -/
theorem lineHeat_norm_le a v f :
    ‖lineHeat period a v f‖ ≤ ‖f‖ := by
  simpa [lineHeat] using (norm_integral_le_of_norm_le (integrable_const ‖f‖ : Integrable (fun _ => ‖f‖) (gaussianReal 0 v))
      (f := lineOrbit period a f) (Eventually.of_forall (fun x => (lineOrbit_norm period a f x).le)))

theorem lineHeat_add a v f g :
    lineHeat period a v (f+g) = lineHeat period a v f + lineHeat period a v g := by
  simp [lineHeat, lineOrbit, map_add]
  exact integral_add (lineOrbit_integrable period a f _) (lineOrbit_integrable period a g _)

theorem lineHeat_smul a v (c : ℝ) f :
    lineHeat period a v (c • f) = c • lineHeat period a v f := by simp [lineHeat, lineOrbit, map_smul, integral_smul]

/-- The actual bounded Gaussian averaging operator. -/
def lineHeatOperator (a : LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := lineHeat period a v
      map_add' := lineHeat_add period a v
      map_smul' := lineHeat_smul period a v }
    1 (fun f => by simpa using lineHeat_norm_le period a v f)

@[simp] theorem lineHeatOperator_apply a v f :
    lineHeatOperator period a v f = lineHeat period a v f := rfl

/-- The heat average commutes with every cylinder translation. -/
theorem lineHeat_translation a v b f :
    translation period b (lineHeat period a v f) = lineHeat period a v (translation period b f) := by
  change (translation period b).toContinuousLinearMap (∫ x, lineOrbit period a f x ∂gaussianReal 0 v) = _
  rw [← (translation period b).toContinuousLinearMap.integral_comp_comm (lineOrbit_integrable period a f _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change translation period b (translation period (translationPath period a x) f) =
    translation period (translationPath period a x) (translation period b f)
  rw [translation_add, translation_add, add_comm b]

/-- Addition of Gaussian variances gives the semigroup law on actual cylinder L² fields. -/
theorem lineHeat_semigroup a v w f :
    lineHeat period a v (lineHeat period a w f) = lineHeat period a (v+w) f := by
  calc
    _ = ∫ x, ∫ y, lineOrbit period a f (x+y) ∂gaussianReal 0 w ∂gaussianReal 0 v := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      rw [lineOrbit, lineHeat_translation]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      simp [lineOrbit, translationPath_add, translation_add]
      rw [add_comm (translationPath period a y)]
    _ = ∫ p, lineOrbit period a f (p.1+p.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 w) :=
      (integral_prod _ ((fun (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] ↦ show Integrable (fun p => lineOrbit period a f (p.1 + p.2)) (μ.prod ν) by
          apply Integrable.of_bound ((lineOrbit_continuous period a f).comp
            (continuous_fst.add continuous_snd)).aestronglyMeasurable ‖f‖
          exact Eventually.of_forall (fun p => (lineOrbit_norm period a f (p.1+p.2)).le)) _ _)).symm
    _ = ∫ x, lineOrbit period a f x ∂(gaussianReal 0 v ∗ gaussianReal 0 w) := by
      rw [Measure.conv]
      exact (integral_map_of_stronglyMeasurable
        (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) by fun_prop)
        (lineOrbit_continuous period a f).stronglyMeasurable).symm
    _ = _ := by rw [(show (gaussianReal 0 v) ∗ (gaussianReal 0 w) = gaussianReal 0 (v+w) by simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w)))]; rfl

/-- Different coordinate heat averages commute, since all cylinder translations commute. -/
theorem lineHeat_commute a b v w f :
    lineHeat period a v (lineHeat period b w f) = lineHeat period b w (lineHeat period a v f) := by
  change (lineHeatOperator period a v) (∫ x, lineOrbit period b f x ∂gaussianReal 0 w) = _
  rw [← (lineHeatOperator period a v).integral_comp_comm (lineOrbit_integrable period b f _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact (lineHeat_translation period a v (translationPath period b x) f).symm

/-- Fixed standard-Gaussian representation of every nonnegative-variance average. -/
theorem lineHeat_eq_standardGaussian a v f :
    lineHeat period a v f = ∫ x, lineOrbit period a f (Real.sqrt (v : ℝ) * x) ∂gaussianReal 0 1 := by
  have hC : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by aesop
  have hB := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (Real.sqrt (v : ℝ))
  have hA : Measure.map (Real.sqrt (v : ℝ) * ·) (gaussianReal 0 1) = gaussianReal 0 v := by aesop
  clear hB hC
  rw [lineHeat, ← hA, integral_map_of_stronglyMeasurable (by fun_prop)
    (lineOrbit_continuous period a f).stronglyMeasurable]

/-- The Gaussian operators are strongly continuous in their nonnegative variance parameter. -/
theorem lineHeat_continuous a f :
    Continuous (fun v => lineHeat period a v f) := by
  simp_rw [lineHeat_eq_standardGaussian]
  apply continuous_of_dominated
    (bound := fun _ => ‖f‖)
  · intro v
    apply ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · aesop
  · exact integrable_const _
  · apply Eventually.of_forall
    intro x
    exact (lineOrbit_continuous period a f).comp
      ((Real.continuous_sqrt.comp continuous_subtype_val).mul_const x)

end EulerGaussianCylinderHeat
