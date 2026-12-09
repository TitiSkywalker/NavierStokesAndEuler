module

public import Euler.AnglePrimitiveMap
public import Euler.CylinderAngleRepresentative
public import Euler.CylinderScalarPrimitive
public import Euler.CylinderScalarClassical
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
public import Init.Tactics

@[expose] public section

/-!
# The actual scalar L² primitive represents the classical pressure integral

The fixed scalar embedding has a norm-one left inverse. Applying the already
proved vector H3 evaluation theorem to this embedding identifies the actual
scalar L² primitive with the literal normalized periodic integral.
-/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerCylinderSmoothOrbit EulerCylinderSobolevSpace
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]

theorem embed_smooth u
    (hu : ContDiff ℝ ∞ (fun a => translate P a u)) : SmoothOrbit P (embed P u) := by
  change ContDiff ℝ ∞ _
  rw [(funext (fun a => (map_translation P scalarEmbed a u).symm) : (fun a => translate P a (embed P u)) =
      (fun a => embed P (translate P a u)))]
  exact (embed P).contDiff.comp hu

/-- The vector H3 reconstruction theorem transfers to the actual scalar primitive. -/
theorem primitive_ae_classical u
    (hu : ContDiff ℝ ∞ (fun a => translate P a u))
    f q (hf : Continuous f)
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)
    (hq : ∀ (y : Space) (θ : ℝ), q (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ) :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] q := by
  let J := sobolev P 3 (embed P u) (embed_smooth P u hu)
  have hA : value P J = embed P u :=
    sobolev_value P 3 (embed P u) (embed_smooth P u hu)
  have hr := EulerCylinderAnglePrimitive.primitive_ae_classical P J
    (fun x => scalarEmbed (f x)) (fun x => scalarEmbed (q x)) (scalarEmbed.continuous.comp hf)
    (show (value P J : LiftDomain P → Space) =ᵐ[liftMeasure P] fun x => scalarEmbed (f x) by
        rw [hA]
        filter_upwards [map_ae P scalarEmbed u,hrep] with x he hx
        exact he.trans (congrArg scalarEmbed hx)) (fun y ↦ show (∫ s in (0 : ℝ)..P, scalarEmbed (f (y,(s : AddCircle P)))) = 0 by
        have hB : Continuous (fun s : ℝ => f (y,(s : AddCircle P))) :=
          hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))
        rw [scalarEmbed.intervalIntegral_comp_comm (hB.intervalIntegrable 0 P),hmean,map_zero]) (fun y θ ↦ show scalarEmbed (q (y,(θ : AddCircle P))) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => scalarEmbed (f (y,(s : AddCircle P)))) θ by
        rw [hq]
        exact EulerAngleMeanZeroPrimitive.primitive_map scalarEmbed P _
          (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ)
  rw [hA] at hr
  filter_upwards [hr,map_ae P scalarProject (EulerCylinderAnglePrimitive.primitive P (embed P u))]
    with x hq' hp
  exact hp.trans ((congrArg scalarProject hq').trans (project_embed (q x)))

/-- The actual scalar primitive is exactly the descended normalized integral. -/
theorem primitive_ae_constructed u
    (hu : ContDiff ℝ ∞ (fun a => translate P a u))
    f hf
    (hrep : (u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f)
    hmean :
    (primitive P u : LiftDomain P → ℝ) =ᵐ[liftMeasure P] classicalPrimitive P f hf hmean :=
  primitive_ae_classical P u hu f (classicalPrimitive P f hf hmean) hf hrep hmean
    (classicalPrimitive_cover P f hf hmean)

end EulerCylinderScalarPrimitive
