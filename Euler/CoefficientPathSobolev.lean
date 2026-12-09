module

public import Euler.SobolevOperatorCoordinates
public import Euler.CoefficientPathSmooth
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude

@[expose] public section

/-! The constructed coefficient jets act continuously in operator norm
on every finite cylinder Sobolev space. -/

noncomputable section

namespace EulerCoefficientPath

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSobolevCoefficientPressure

open scoped ContDiff BoundedContinuousFunction

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance instNormedAddCommGroupContinuousLinearMapRealIdSpace_CoefficientPathSobolev : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSpace_CoefficientPathSobolev : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionSpaceContinuousLinearMapRealId_CoefficientPathSobolev : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionSpaceContinuousLinearMapId_CoefficientPathSobolev : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable (P : ℝ) [Fact (0 < P)]
  (A : C(K, Space →ᵇ Space →L[ℝ] Space))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

def sobolevOperator (q : ℕ) (t : K) : SobolevSpace P q →L[ℝ] SobolevSpace P q :=
  coefficientSobolevOperator P (coefficientJet P A hA q t)

@[simp] theorem sobolevOperator_value q t u :
    value P (sobolevOperator P A hA q t u) =
      (smoothCoefficient P A hA t).operator (value P u) :=
  coefficientSobolevOperator_value P (coefficientJet P A hA q t) u

theorem sobolevOperator_value_comp q t :
    (valueOperator P q).comp (sobolevOperator P A hA q t) =
      (smoothCoefficient P A hA t).operator.comp (valueOperator P q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_value P A hA q t u

theorem sobolevOperator_derivative q t i
    u :
    derivativeOperator P q i (sobolevOperator P A hA (q+1) t u) =
      sobolevOperator P A hA q t (derivativeOperator P q i u) +
      sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u) := by
  apply value_injective P
  have h₁ := derivativeOperator_hasDerivAt P i (sobolevOperator P A hA (q+1) t u)
  rw [sobolevOperator_value] at h₁
  change value P (derivativeOperator P q i (sobolevOperator P A hA (q+1) t u)) =
    value P (sobolevOperator P A hA q t (derivativeOperator P q i u)) +
    value P (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
      (orbitDerivativePath_orbit A hA (standardDirection i).1) q t (truncateOperator P q u))
  simp [sobolevOperator_value,value_truncateOperator]
  exact h₁.unique ((smoothCoefficient P A hA t).product_hasDerivAt
      (smoothCoefficient P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) t)
      (standardDirection i) (fun x => (cylinder_fieldDerivative P A hA t (standardDirection i) x).symm)
      (value P u) (value P (derivativeOperator P q i u)) (derivativeOperator_hasDerivAt P i u))

theorem sobolevOperator_derivative_comp q t i :
    (derivativeOperator P q i).comp (sobolevOperator P A hA (q+1) t) =
      (sobolevOperator P A hA q t).comp (derivativeOperator P q i) +
      (sobolevOperator P (orbitDerivativePath A (standardDirection i).1)
        (orbitDerivativePath_orbit A hA (standardDirection i).1) q t).comp (truncateOperator P q) := by
  apply ContinuousLinearMap.ext
  intro u
  exact sobolevOperator_derivative P A hA q t i u

theorem sobolevOperator_continuous_aux q :
    ∀ (A : C(K, Space →ᵇ Space →L[ℝ] Space))
      (hA : ContDiff ℝ ∞ (translateCoefficientPath A)),
      Continuous (sobolevOperator P A hA q ·) := by
  induction q with
  | zero =>
    intro A hA
    apply continuous_of_valueComposition P
    simp_rw [sobolevOperator_value_comp]
    apply (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P 0)
  | succ q ih =>
    intro A hA
    apply continuous_of_value_and_derivatives P q
    · simp_rw [sobolevOperator_value_comp]
      apply (smoothCoefficient_operator_continuous P A hA).clm_comp_const (valueOperator P (q+1))
    · intro i
      simp_rw [sobolevOperator_derivative_comp]
      exact ((ih A hA).clm_comp_const (derivativeOperator P q i)).add
        ((ih (orbitDerivativePath A (standardDirection i).1)
          (orbitDerivativePath_orbit A hA (standardDirection i).1)).clm_comp_const (truncateOperator P q))

theorem sobolevOperator_continuous q :
    Continuous (sobolevOperator P A hA q ·) :=
  sobolevOperator_continuous_aux P q A hA

end EulerCoefficientPath
