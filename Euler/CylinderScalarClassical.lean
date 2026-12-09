module

public import Euler.AnglePrimitiveSpatialRegularity
public import Euler.CylinderTimeRegularity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The literal periodic scalar pressure primitive, with actual smoothness and normalization. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)

omit [Fact (0 < P)] in
theorem scalarAngle_periodic (y : Space) : Function.Periodic (fun s : ℝ => f (y,(s : AddCircle P))) P := by aesop

/-- The normalized integral descended to the actual periodic cylinder. -/
def classicalPrimitive (x : LiftDomain P) : ℝ :=
  (EulerAngleMeanZeroPrimitive.primitive_periodic P (fun s => f (x.1,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f x.1) (hmean x.1)).lift x.2

omit [Fact (0 < P)] in
theorem classicalPrimitive_cover (y : Space) (θ : ℝ) :
    classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ :=
  Function.Periodic.lift_coe _ θ

omit [Fact (0 < P)] in
/-- The literal angular derivative is the original scalar field. -/
theorem classicalPrimitive_angle (y : Space) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => classicalPrimitive P f hf hmean (y,(s : AddCircle P)))
      (f (y,(θ : AddCircle P))) θ := by
  rw [(funext (classicalPrimitive_cover P f hf hmean y) : (fun s : ℝ => classicalPrimitive P f hf hmean (y,(s : AddCircle P))) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))))]
  exact EulerAngleMeanZeroPrimitive.primitive_hasDerivAt P _
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) θ

/-- The actual normalized integral is smooth in all cylinder variables. -/
theorem classicalPrimitive_smooth
    (hfs : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (classicalPrimitive P f hf hmean) x) := by
  let F : Space × ℝ → ℝ := localFieldLift P f 0
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
  rw [(show x = coveringMap P (x.1,θ) by
      apply Prod.ext
      · rfl
      · exact hθ.symm),localFieldLift_cover]
  rw [(show localFieldLift P (classicalPrimitive P f hf hmean) 0 =
      fun z : LiftTangent => EulerAngleMeanZeroPrimitive.primitive P (fun s => F (z.1,s)) z.2 by
      funext z
      simp only [localFieldLift,Prod.snd_zero,zero_add,classicalPrimitive_cover,F])]
  exact (EulerAngleMeanZeroPrimitive.primitive_joint_contDiff P (le_of_lt (Fact.out : 0 < P)) F (hfs 0 : ContDiff ℝ ∞ F)).comp (contDiff_const.add contDiff_id)

omit [Fact (0 < P)] in
/-- Angular integration does not spread spatial support. -/
theorem classicalPrimitive_zero (y : Space) (hy : ∀ θ : AddCircle P, f (y,θ) = 0) (θ : AddCircle P) :
    classicalPrimitive P f hf hmean (y,θ) = 0 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [classicalPrimitive_cover]
  simp only [(funext (fun r => hy r) : (fun r : ℝ => f (y,(r : AddCircle P))) = fun _ => 0),EulerAngleMeanZeroPrimitive.primitive,EulerAngleMeanZeroPrimitive.rawPrimitive,
    intervalIntegral.integral_zero,smul_zero,sub_zero]

end EulerCylinderScalarPrimitive
