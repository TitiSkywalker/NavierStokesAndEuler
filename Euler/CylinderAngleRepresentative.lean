module

public import Euler.CylinderAnglePrimitive
public import Euler.SobolevPointEvaluation
public import Euler.AnglePrimitiveKernel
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

/-! The genuine cylinder L² angular operator represents the literal classical primitive. -/

noncomputable section

namespace EulerCylinderAnglePrimitive

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation EulerSpatialSobolevInverse EulerPressureSpatialRegularity

variable (P : ℝ) [Fact (0 < P)]

theorem sobolevKernel_continuous {q} u :
    Continuous (fun s => s • sobolevTranslation P q (angleShift P s) u) :=
  continuous_id.smul ((sobolevTranslation_continuous P u).comp (angleShift_continuous P))

theorem pointEvaluation_translation u a x :
    pointEvaluation P x (sobolevTranslation P 3 a u) = representative P u (x+a) := by
  apply pointEvaluation_eq P x (sobolevTranslation P 3 a u)
    (fun y => representative P u (y+a))
    ((representative_continuous P u).comp (continuous_id.add continuous_const))
  filter_upwards [translation_ae P a (value P u),
    (measurePreserving_translation P a).quasiMeasurePreserving.ae (representative_ae P u)] with y hy hr
  change translation P a (value P u) y = _
  exact hy.trans hr

/-- Evaluation of the constructed L² operator gives the actual normalized integral. -/
theorem pointEvaluation_primitive_classical u
    f (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))=0)
    y (θ : ℝ) :
    pointEvaluation P (y,(θ : AddCircle P)) (sobolevPrimitive P 3 u) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ := by
  rw [(fun u x ↦ show pointEvaluation P x (sobolevPrimitive P 3 u) =
        P⁻¹ • (∫ s in (0 : ℝ)..P, s • representative P u (x+angleShift P s)) by
      rw [(fun {q : ℕ} u ↦ show sobolevPrimitive P q u = P⁻¹ • (∫ s in (0 : ℝ)..P, s • sobolevTranslation P q (angleShift P s) u) by
          apply value_injective P
          change primitive P (value P u) = (valueOperator P q)
            (P⁻¹ • (∫ s in (0 : ℝ)..P, s • sobolevTranslation P q (angleShift P s) u))
          simp only [map_smul, ← (valueOperator P q).intervalIntegral_comp_comm ((sobolevKernel_continuous P u).intervalIntegrable 0 P)]
          change P⁻¹ • (∫ s in (0 : ℝ)..P, kernelCurve P (value P u) s) = _
          congr 1), map_smul,
        ← (pointEvaluation P x).intervalIntegral_comp_comm
          ((sobolevKernel_continuous P u).intervalIntegrable 0 P)]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      change pointEvaluation P x (s • sobolevTranslation P 3 (angleShift P s) u) =
        s • representative P u (x+angleShift P s)
      rw [map_smul, pointEvaluation_translation]), representative_eq P u f hf hrep]
  simpa [angleShift, Prod.mk_add_mk, add_zero, AddCircle.coe_add] using (EulerAngleMeanZeroPrimitive.primitive_eq_translation_kernel P
      (ne_of_gt (Fact.out : 0 < P)) (fun s => f (y,(s : AddCircle P)))
      (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P))) (show Function.Periodic (fun s : ℝ => f (y,(s : AddCircle P))) P by
          intro s
          change f (y,((s+P : ℝ) : AddCircle P)) = f (y,(s : AddCircle P))
          rw [AddCircle.coe_add_period]) (hmean y) θ).symm

/-- Classical identification holds as equality of actual L² representatives. -/
theorem primitive_ae_classical (u : SobolevSpace P 3)
    f q (hf : Continuous f)
    (hrep : (value P u : LiftDomain P → Vector3)=ᵐ[liftMeasure P] f)
    (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P)))=0)
    (hq : ∀ (y : Vector3) (θ : ℝ), q (y,(θ : AddCircle P)) =
      EulerAngleMeanZeroPrimitive.primitive P (fun s => f (y,(s : AddCircle P))) θ) :
    (primitive P (value P u) : LiftDomain P → Vector3)=ᵐ[liftMeasure P] q := by
  filter_upwards [representative_ae P (sobolevPrimitive P 3 u)] with x hx
  exact hx.trans ((fun x ↦ show representative P (sobolevPrimitive P 3 u) x = q x by
      obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective x.2
      rw [(show x=(x.1,(θ : AddCircle P)) by
          apply Prod.ext
          · rfl
          · exact hθ.symm)]
      exact (pointEvaluation_primitive_classical P u f hf hrep hmean x.1 θ).trans (hq x.1 θ).symm) x)

end EulerCylinderAnglePrimitive
