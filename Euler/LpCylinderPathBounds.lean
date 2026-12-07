module

public import Euler.LpCylinderRectangularRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Actual mixed coefficient jets in the uniform-time L² operator norm. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (P : ℝ) [Fact (0 < P)] {E F K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

local instance instNormedAddCommGroupContinuousLinearMapRealId_euler_LpCylinderPathBounds : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_euler_LpCylinderPathBounds : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionSpaceContinuousLinearMapRealId_LpCylinderPathBounds : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionSpaceContinuousLinearMapId_LpCylinderPathBounds : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
local instance instNormedAddCommGroupContinuousMapBoundedContinuousFunctionSpaceContinuousLinearMapRealId_LpCylinderPathBounds : NormedAddCommGroup C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
local instance instNormedSpaceRealContinuousMapBoundedContinuousFunctionSpaceContinuousLinearMapId_LpCylinderPathBounds : NormedSpace ℝ C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedAddCommGroup (CylinderL2 P E) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedSpace ℝ (CylinderL2 P E) := inferInstance
local instance instNormedAddCommGroupSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_LpCylinderPathBounds : NormedAddCommGroup (CylinderL2 P F) := inferInstance
local instance instNormedSpaceRealSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_1_LpCylinderPathBounds : NormedSpace ℝ (CylinderL2 P F) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedAddCommGroup (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedSpace ℝ (CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
local instance instNormedAddCommGroupContinuousMapContinuousLinearMapRealIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedAddCommGroup C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance
local instance instNormedSpaceRealContinuousMapContinuousLinearMapIdSubtypeAEEqFunLiftDomainLiftMeasureMemAddSubgroupCylinderL2_LpCylinderPathBounds : NormedSpace ℝ C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := inferInstance

def mixedOperatorPath (A : C(K,Space →ᵇ E →L[ℝ] F)) (a : LiftTangent) :
    C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F) := fullPathMap P (translateCoefficientPath A a.1)

theorem mixedOperatorPath_bound (A : C(K,Space →ᵇ E →L[ℝ] F))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (mixedOperatorPath P A) a‖ ≤ C := by
  let f := translateCoefficientPath A
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ Space ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hA a (by simp)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(K,Space →ᵇ E →L[ℝ] F)) (G := C(K,CylinderL2 P E →L[ℝ] CylinderL2 P F))
    (fullPathMap P) ((hA.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff).contDiffAt (x := a))
    (n := n) (by simp)
  exact hleft.trans ((mul_le_mul_of_nonneg_right (fullPathMap_norm P)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

end EulerLpCylinderRectangular
