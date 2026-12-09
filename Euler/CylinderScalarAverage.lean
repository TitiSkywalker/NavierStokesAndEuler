module

public import Euler.CylinderAngleAverageRepresentative
public import Euler.CylinderScalarRepresentative
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual scalar average-zero condition gives literal pointwise zero angular mean. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerCylinderSobolevSpace
  EulerCylinderAngleAverage
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

/-- No pointwise mean-zero condition is assumed for the representative: it
follows from the zero average of the actual scalar L² class. -/
theorem scalar_mean_zero u
    (hu : ContDiff ℝ ∞ (fun a => translate P a u))
    f (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hz : average P u = 0) (y : Space) :
    (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0 := by
  let J := sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hB : value P J = embed P u :=
    sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hA := (average_eq_zero_iff P J (fun x => scalarEmbed (f x))
    (scalarEmbed.continuous.comp hf) (show (value P J : LiftDomain P → Space) =ᵐ[liftMeasure P] fun x => scalarEmbed (f x) by
        rw [hB]
        filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
        exact he.trans (congrArg scalarEmbed hx))).1 (show average P (value P J) = 0 by
        simp only [hB, average_intertwines P (embed P) (fun s v => map_translation P scalarEmbed (0,s) v), hz, map_zero]) y
  have hC : Continuous (fun s : ℝ => f (y,(s : AddCircle P))) :=
    hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
  rw [scalarEmbed.intervalIntegral_comp_comm (hC.intervalIntegrable 0 P)] at hA
  simpa [project_embed,map_zero] using (congrArg scalarProject hA)

end EulerCylinderScalarPrimitive
