module

public import Euler.CylinderAngleAverageRepresentative
public import Euler.CylinderTimeRegularity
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

/-! Actual angular means of the reconstructed continuous-time cylinder fields. -/

noncomputable section

namespace EulerCylinderAngleAverage

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual L² kernel condition and the literal classical mean agree at every time. -/
theorem pointField_mean_zero_iff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) (t : K) :
    average P (p t) = 0 ↔
      ∀ y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0 := by
  have h := average_eq_zero_iff P (sobolevPath P 3 p hp t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  simpa only [sobolevPath_value] using h

theorem pathAverage_orbit_contDiff (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (pathAverage P p)) := by
  simpa only [Function.comp_def, pathAverage_translation] using
    (pathAverage (K := K) (V := Vector3) P).contDiff.comp hp

end EulerCylinderAngleAverage
