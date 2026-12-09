module

public import Euler.BoundedCoefficientSmooth
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
open EulerMeanSolenoidal

@[expose] public section

/-! Actual derivatives and factorial bounds for the translated multiplication operators. -/

noncomputable section

namespace EulerMeanCoefficients

open EulerSmoothLimit MeasureTheory InnerProductSpace
open scoped ContDiff BoundedContinuousFunction

section BoundedFields

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Evaluating a parameter derivative gives the ordinary spatial derivative at the translated point. -/
theorem BoundedSmoothField.iteratedFDeriv_translation_apply (A : BoundedSmoothField V)
    n a x v :
    (iteratedFDeriv ℝ n (translated A.field) a v) x =
      iteratedFDeriv ℝ n (A.field : Space → V) (x+a) v := by
  let ev : (Space →ᵇ V) →L[ℝ] V := BoundedContinuousFunction.evalCLM ℝ x
  have hv := congrArg (fun L => L v) (ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
      (E := Space) (F := Space →ᵇ V) (G := V) ev
      (A.translation_contDiff.contDiffAt (x := a)) (i := n) (by simp))
  change iteratedFDeriv ℝ n (fun b => A.field (x+b)) a v =
    (iteratedFDeriv ℝ n (translated A.field) a v) x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- Passing from pointwise spatial bounds to parameter derivatives in sup norm costs no constant. -/
theorem BoundedSmoothField.norm_iteratedFDeriv_translation_le (A : BoundedSmoothField V)
    n C (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : Space → V) x‖ ≤ C) a :
    ‖iteratedFDeriv ℝ n (translated A.field) a‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (by positivity))).2
  intro x
  rw [A.iteratedFDeriv_translation_apply]
  exact ((iteratedFDeriv ℝ n (A.field : Space → V) (x+a)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hbound (x+a)) (by positivity))

end BoundedFields

local instance instNormedAddCommGroupField_BoundedCoefficientJets : NormedAddCommGroup Field := inferInstance
local instance instNormedSpaceRealField_BoundedCoefficientJets : NormedSpace ℝ Field := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdSubtypeAEEqFunSpaceVolumeMemAddSubgroupL2_BoundedCoefficientJets : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSubtypeAEEqFunSpaceVolumeMemAddSubgroupL2_BoundedCoefficientJets : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance

theorem multiplierTranslation_contDiff (A : BoundedSmoothField (Space →L[ℝ] Space)) :
    ContDiff ℝ ∞ (fun a => multiplier (translated A.field a)) := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Field)
    (F := EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2) multiplierMap).comp A.translation_contDiff

theorem norm_iteratedFDeriv_multiplierTranslation_le
    (A : BoundedSmoothField (Space →L[ℝ] Space)) n C (hC : 0 ≤ C)
    (hbound : ∀ x, ‖iteratedFDeriv ℝ n (A.field : Space → Space →L[ℝ] Space) x‖ ≤ C)
    a :
    ‖iteratedFDeriv ℝ n (fun b => multiplier (translated A.field b)) a‖ ≤ C := by
  exact (ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Space)
      (F := Field) (G := L2 →L[ℝ] L2)
      multiplierMap (A.translation_contDiff.contDiffAt (x := a)) (n := n) (by simp)).trans ((mul_le_mul_of_nonneg_right (multiplierMap.opNorm_le_bound zero_le_one (fun A => by
      simpa [one_mul, multiplierMap_apply] using multiplier_norm_le A) : ‖multiplierMap‖ ≤ 1) (norm_nonneg _)).trans
    (by simpa [one_mul] using A.norm_iteratedFDeriv_translation_le n C hC hbound a))

end EulerMeanCoefficients
