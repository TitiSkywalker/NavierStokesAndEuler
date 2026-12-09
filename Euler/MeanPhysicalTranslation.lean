module

public import Euler.MeanOperatorTranslation
public import Euler.MeanFixedCoefficientGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Euler.MeanStrongEstimates

@[expose] public section

/-!
# Spatial orbit estimates for the actual physical mean fields

Frame multiplication preserves genuine translation regularity and factorial
bounds. These identities apply to the physical velocity, its actual time
derivative, and the pressure residual constructed by the strong mean solve.
-/

noncomputable section

namespace EulerMeanPhysicalTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanVariationalInverse EulerTimeLp EulerVolterraConvolution
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerTimeLpCoefficientMap EulerTimeLpCoefficientGevrey EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)

/-- Genuine spatial regularity survives multiplication by the actual frame. -/
theorem frameApply_translation_contDiff F
    (v : TimeLp T solenoidalSpace) {n}
    (hF : ContDiff ℝ n (fun a => translatePath T a F))
    (hv : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a v)) :
    ContDiff ℝ n (fun a =>
      timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) := Eq.mpr (congrArg (fun g : Space → TimeLp T L2 => ContDiff ℝ n g)
    ((funext (fun a => (frameMultiplier_translate T hT a F v).symm) : (fun a : Space => timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) v)) =
   fun a : Space => timeMultiplier T hT (solenoidalFrame T (translatePath T a F))
   (timeSolenoidalTranslation T a v)))) ((contDiff_timeMultiplier T hT
       (fun a : Space => solenoidalFrame T (translatePath T a F)) (contDiff_solenoidalFrame T (fun a : Space => translatePath T a F) hF)).clm_apply hv)

end EulerMeanPhysicalTranslation

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanPhysicalTranslation
  EulerTimeLp EulerVolterraConvolution EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

theorem velocityDerivative_orbit_eq :
    (fun a => timeTranslation T a s.velocityDerivative) =
      fun a => timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp) +
        timeTranslation T a (timeMultiplier T hT (solenoidalFrame T F) s.acceleration) :=
  funext (fun a => (timeTranslation T a).map_add _ _)

/-- The physical velocity has the genuine spatial regularity of the coordinate velocity. -/
theorem velocityField_translation_contDiff {n}
    (hF : ContDiff ℝ n (fun a => translatePath T a F))
    (hv : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a s.velocityLp)) :
    ContDiff ℝ n (fun a => timeTranslation T a s.velocityField) :=
  frameApply_translation_contDiff T hT F s.velocityLp hF hv

/-- This is spatial regularity of the actual time derivative B_t. -/
theorem velocityDerivative_translation_contDiff {n}
    (hF : ContDiff ℝ n (fun a => translatePath T a F))
    (hF₁ : ContDiff ℝ n (fun a => translatePath T a F₁))
    (hv : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a => timeTranslation T a s.velocityDerivative) :=
  Eq.mpr (congrArg (fun g => ContDiff ℝ n g) s.velocityDerivative_orbit_eq)
    ((frameApply_translation_contDiff T hT F₁ s.velocityLp hF₁ hv).add
      (frameApply_translation_contDiff T hT F s.acceleration hF ha))

end EulerMeanVariationalInverse.StrongMeanEvolution
