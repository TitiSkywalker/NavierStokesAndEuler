module

public import Euler.CylinderScalarPrimitive
public import Euler.CylinderTimeRegularity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Jointly continuous scalar representatives of actual smooth cylinder L² paths. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K,CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))

/-- A fixed norm-one embedding lets the existing bounded H3 evaluation recover
the genuine scalar field without making a new representative choice. -/
def scalarPointField (t : K) (x : LiftDomain P) : ℝ :=
  scalarProject (pointField P (pathMap P scalarEmbed p)
    (pathMap_orbit_contDiff P scalarEmbed p hp) t x)

theorem scalarPointField_smooth t x :
    ContDiff ℝ ∞ (localFieldLift P (scalarPointField P p hp t) x) :=
  scalarProject.contDiff.comp
    (pointField_smooth P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp) t x)

theorem scalarPointField_continuous t :
    Continuous (scalarPointField P p hp t) :=
  smoothField_continuous P _ (scalarPointField_smooth P p hp t)

theorem scalarPointField_ae t :
    (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] scalarPointField P p hp t := by
  filter_upwards [map_ae P scalarEmbed (p t),
    pointField_ae P (pathMap P scalarEmbed p)
      (pathMap_orbit_contDiff P scalarEmbed p hp) t] with x he hr
  change (map P scalarEmbed (p t)) x = _ at hr
  simpa [project_embed, scalarPointField] using (congrArg scalarProject (he.symm.trans hr))

/-- Any continuous scalar representative is this same jointly continuous field. -/
theorem scalarPointField_eq t f (hf : Continuous f)
    (hrep : (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f) :
    scalarPointField P p hp t = f :=
  Measure.eq_of_ae_eq ((scalarPointField_ae P p hp t).symm.trans hrep)
    (scalarPointField_continuous P p hp t) hf

end EulerCylinderScalarPrimitive
