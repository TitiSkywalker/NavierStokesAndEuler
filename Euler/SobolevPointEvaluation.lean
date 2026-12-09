module

public import Euler.ClassicalPressureCurl
public import Euler.CylinderSobolevEmbedding
public import Aesop.BuiltinRules
public import Init.Classical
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

/-! Actual continuous representatives and point evaluation as bounded linear maps on cylinder H3. -/

noncomputable section

namespace EulerSobolevPointEvaluation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMollifierUniform EulerClassicalPressureCurl
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual continuous representative of a genuine cylinder H3 field. -/
def representative (u : SobolevSpace period 3) : LiftDomain period → Vector3 :=
  Classical.choose (exists_continuous_representative period (value period u) (toJet period u))

/-- The chosen representative is actually continuous. -/
theorem representative_continuous u : Continuous (representative period u) :=
  (Classical.choose_spec (exists_continuous_representative period (value period u) (toJet period u))).1

/-- The chosen representative agrees almost everywhere with the actual L² field. -/
theorem representative_ae u :
    (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] representative period u :=
  (Classical.choose_spec (exists_continuous_representative period (value period u) (toJet period u))).2

/-- Continuous representatives of the same actual L² field agree pointwise. -/
theorem representative_eq u g
    (hg : Continuous g) (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    representative period u = g :=
  Measure.eq_of_ae_eq ((representative_ae period u).symm.trans hrep)
    (representative_continuous period u) hg

/-- The actual representative obeys the pointwise H3 evaluation bound at every point. -/
theorem representative_bound u x :
    ‖representative period u x‖ ≤ sobolevEmbeddingConstant period 3*‖u‖ := by
  have hx := Measure.dense_of_ae (show ∀ᵐ y ∂liftMeasure period, ‖representative period u y‖ ≤ sobolevEmbeddingConstant period 3*‖u‖ by
      filter_upwards [value_ae_bound period (le_refl 3) u,representative_ae period u] with y hy he
      rwa [← he]) x
  rwa [(isClosed_le (representative_continuous period u).norm continuous_const : IsClosed {y | ‖representative period u y‖ ≤ sobolevEmbeddingConstant period 3*‖u‖}).closure_eq] at hx

/-- Addition of actual H3 fields gives pointwise addition of their continuous representatives. -/
theorem representative_add u v :
    representative period (u+v) = fun x => representative period u x+representative period v x := by
  apply representative_eq period (u+v) _ ((representative_continuous period u).add (representative_continuous period v))
  filter_upwards [Lp.coeFn_add (value period u) (value period v),representative_ae period u,representative_ae period v] with x ha hu hv
  change (value period u+value period v) x = _
  simpa [Pi.add_apply,hu,hv] using ha

/-- Scalar multiplication of actual H3 fields gives pointwise scalar multiplication of their continuous representatives. -/
theorem representative_smul (c : ℝ) u :
    representative period (c • u) = fun x => c • representative period u x := by
  apply representative_eq period (c • u) _ ((representative_continuous period u).const_smul c)
  filter_upwards [Lp.coeFn_smul c (value period u),representative_ae period u] with x hs hu
  change (c • value period u) x = _
  simpa [Pi.smul_apply,hu] using hs

/-- Evaluation of the actual continuous representative is a bounded linear map on cylinder H3. -/
def pointEvaluation (x : LiftDomain period) : SobolevSpace period 3 →L[ℝ] Vector3 :=
  ({ toFun := fun u => representative period u x
     map_add' := fun u v => congrFun (representative_add period u v) x
     map_smul' := fun c u => congrFun (representative_smul period c u) x } :
    SobolevSpace period 3 →ₗ[ℝ] Vector3).mkContinuous (sobolevEmbeddingConstant period 3)
      (representative_bound period · x)

/-- The bounded evaluation operator returns the value of every actual continuous representative. -/
theorem pointEvaluation_eq x u
    g (hg : Continuous g)
    (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    pointEvaluation period x u = g x := congrFun (representative_eq period u g hg hrep) x

end EulerSobolevPointEvaluation
