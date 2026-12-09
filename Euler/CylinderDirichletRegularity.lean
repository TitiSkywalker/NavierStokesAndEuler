module

public import Euler.FixedEvolutionRegularity
public import Euler.CylinderDirichletTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
open EulerTransverseFixedEvolution

@[expose] public section

/-!
# Actual mixed-translation smoothness of the cylinder history

The translated variational problems live on one fixed Hilbert space.
Smoothness follows from their genuine coercive inverses, and exact covariance
identifies that family with the translation orbit of the constructed field.
No regularity assumption is imposed on a solved history field.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerTimeLp EulerTimeLpBoundedMap EulerVolterraConvolution EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)

local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedAddCommGroup (CylinderL2 P U) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedSpace ℝ (CylinderL2 P U) := inferInstance
local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedAddCommGroup (CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedSpace ℝ (CylinderL2 P E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedAddCommGroup (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedSpace ℝ (CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_CylinderDirichletRegularity : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P U →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedAddCommGroup C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_CylinderDirichletRegularity : NormedSpace ℝ C(Icc (0 : ℝ) T,CylinderL2 P E →L[ℝ] CylinderL2 P E) := inferInstance

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameOrbit_contDiff (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).frame P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivativeOrbit_contDiff (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).frameDerivative P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := U) (F := E) P).contDiff.comp
    (hQ₁.comp contDiff_fst)

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessianOrbit_contDiff (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => (D.shifted a.1).hessian P) :=
  (fullPathMap (K := Icc (0 : ℝ) T) (E := E) (F := E) P).contDiff.comp
    (hH.comp contDiff_fst)

variable (hQ : ContDiff ℝ ∞ (translateCoefficientPath D.Q))
  (hQ₁ : ContDiff ℝ ∞ (translateCoefficientPath D.Q₁))
  (hH : ContDiff ℝ ∞ (translateCoefficientPath D.H))

include hQ hQ₁ hH

theorem velocityPath_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (pathTranslate P · f)) :
    ContDiff ℝ ∞ (pathTranslate P · (D.velocityPath P (pathLp T D.time_pos.le f))) := by
  convert (continuousVelocity_contDiff T D.time_pos.le
      (fun a : LiftTangent => (D.shifted a.1).frame P)
      (fun a => (D.shifted a.1).frameDerivative P)
      (fun a => (D.shifted a.1).hessian P)
      D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
      (fun a => (D.shifted a.1).frame_derivative P)
      D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
      (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
      (pathTranslate P · f) hf) using 1
  funext a
  apply ContinuousMap.ext
  intro t
  apply (D.continuousVelocity_translation P a f t).symm

theorem accelerationPath_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (pathTranslate P · f)) :
    ContDiff ℝ ∞ (pathTranslate P · (D.accelerationPath P f)) := by
  convert (classicalAcceleration_contDiff T D.time_pos.le
      (fun a : LiftTangent => (D.shifted a.1).frame P)
      (fun a => (D.shifted a.1).frameDerivative P)
      (fun a => (D.shifted a.1).hessian P)
      D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
      (fun a => (D.shifted a.1).frame_derivative P)
      D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
      (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
      (pathTranslate P · f) hf) using 1
  funext a
  apply ContinuousMap.ext
  intro t
  apply (D.accelerationPath_translation P a f t).symm

theorem physicalVelocity_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (pathTranslate P · f)) :
    ContDiff ℝ ∞ (pathTranslate P · (D.physicalVelocity P f)) := by
  convert (physicalVelocity_contDiff T D.time_pos.le
      (fun a : LiftTangent => (D.shifted a.1).frame P)
      (fun a => (D.shifted a.1).frameDerivative P)
      (fun a => (D.shifted a.1).hessian P)
      D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
      (fun a => (D.shifted a.1).frame_derivative P)
      D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
      (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
      (pathTranslate P · f) hf) using 1
  funext a
  apply ContinuousMap.ext
  intro t
  apply (D.physicalVelocity_translation P a f t).symm

theorem physicalDerivative_orbit_contDiff (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
    (hf : ContDiff ℝ ∞ (pathTranslate P · f)) :
    ContDiff ℝ ∞ (pathTranslate P · (D.physicalDerivative P f)) := by
  convert (physicalDerivative_contDiff T D.time_pos.le
      (fun a : LiftTangent => (D.shifted a.1).frame P)
      (fun a => (D.shifted a.1).frameDerivative P)
      (fun a => (D.shifted a.1).hessian P)
      D.lower D.lower_pos (fun a => (D.shifted a.1).frame_lower P)
      (fun a => (D.shifted a.1).frame_derivative P)
      D.potential D.potential_nonneg (fun a => (D.shifted a.1).hessian_upper P) D.small
      (D.frameOrbit_contDiff P hQ) (D.frameDerivativeOrbit_contDiff P hQ₁) (D.hessianOrbit_contDiff P hH)
      (pathTranslate P · f) hf) using 1
  funext a
  apply ContinuousMap.ext
  intro t
  apply (D.physicalDerivative_translation P a f t).symm

end EulerCylinderDirichlet.Coefficients
