module

public import Euler.MeanBoundaryFrechet
public import Euler.MeanConcreteTranslation
public import Euler.MeanCoefficientPathJets
public import Euler.MeanFixedCoefficientRegularity
public import Euler.MeanTranslatedInverse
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

@[expose] public section

/-!
# Spatial regularity of the actual source mean operator

All coefficient families here are formed from literal bounded smooth matrix
fields and smooth compact cutoffs. Their operator regularity is proved by
those constructions and then passed through the genuine fixed mean inverse.
-/

noncomputable section

namespace EulerMeanSourceOperatorRegularity

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanCoefficients
  EulerMeanBoundary EulerMeanOperatorTranslation EulerMeanTimeTranslation EulerMeanFixedTranslation
  EulerMeanFixedCoefficientRegularity EulerMeanFixedSpaceInverse EulerMeanTranslatedInverse
  EulerTimeLp EulerCoerciveProjection
open scoped ContDiff

-- Reuse the nested Hilbert-space instances before forming operator families.
local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : SmoothCoefficientPath (Icc (0 : ℝ) T) (Space →L[ℝ] Space))
  (M0 : BoundedSmoothField (Space →L[ℝ] Space)) (χ : Cutoff) (L : ℝ)

/-- The entire translated source mean operator is genuinely smooth in the spatial shift. -/
theorem translatedSourceOperator_contDiff :
    ContDiff ℝ ∞ (fun a => translatedMeanOperator T hT a
      (operatorPath T F.field) (operatorPath T F₁.field) (operatorPath T H.field)
      (multiplier M0.field) (boundaryOperator χ) L) := by
  simpa [translatedMeanOperator, translatePath_operatorPath,
    translateOperator_multiplier, translateOperator_boundary] using (contDiff_fixedMeanOperator T hT
        (fun a => operatorPath T (translatedPath T F.field a))
        (fun a => operatorPath T (translatedPath T F₁.field a))
        (fun a => operatorPath T (translatedPath T H.field a))
        (fun a => multiplier (translated M0.field a))
        (fun a => boundaryOperator (χ.translate a)) L
        (operatorPathTranslation_contDiff T F) (operatorPathTranslation_contDiff T F₁)
        (operatorPathTranslation_contDiff T H) (multiplierTranslation_contDiff M0) (mixedBoundaryOperator_contDiff χ χ : ContDiff ℝ ∞ (fun a => boundaryOperator (χ.translate a))))

/-- The translated primitive in the forcing term is a genuinely smooth operator family. -/
theorem translatedSourcePrimitive_contDiff :
    ContDiff ℝ ∞ (fun a => translatedMeanPrimitive T hT a
      (operatorPath T F.field) (operatorPath T F₁.field)) := by simp [translatedMeanPrimitive, translatePath_operatorPath, contDiff_fixedMeanPrimitive, operatorPathTranslation_contDiff]

/-- The actual source inverse has a smooth spatial orbit when the given forcing does.
The coercivity certificate is supplied by the already proved source boundary estimate. -/
theorem sourceSolution_translation_contDiff c hc
    (hcoercive : ∀ v, c*‖v‖^2 ≤
      ⟪fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L v,v⟫_ℝ)
    f (hf : ContDiff ℝ ∞ (fun a => timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT (operatorPath T F.field) (operatorPath T F₁.field)
        (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L) c hc hcoercive
          (-(fixedMeanPrimitive T hT (operatorPath T F.field) (operatorPath T F₁.field)).adjoint f))) :=
  solution_translation_contDiff T hT (operatorPath T F.field) (operatorPath T F₁.field)
    (operatorPath T H.field) (multiplier M0.field) (boundaryOperator χ) L c hc hcoercive f
    (translatedSourceOperator_contDiff T hT F F₁ H M0 χ L)
    (translatedSourcePrimitive_contDiff T hT F F₁) hf

end EulerMeanSourceOperatorRegularity
