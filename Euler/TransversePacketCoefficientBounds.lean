module

public import Euler.TransversePacketCorrector
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Euler.MeanCoefficientPathJets

@[expose] public section

/-! Explicit polynomial coefficient budgets for the actual transverse potential and slow curl. -/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set EulerSmoothLimit EulerMeanCoefficients EulerGevrey EulerOperatorGevreyCalculus
  EulerSourceNormalCoefficient EulerSourcePotentialCoefficient EulerTransverseBoundedFrame
  EulerTimeLpGramGevrey
open scoped ContDiff BoundedContinuousFunction

def correctorCoefficientRadius (R Ri : ℝ) : ℝ := R+4*Ri+1

def correctorCoefficientAmplitude (C Ri : ℝ) : ℝ :=
  1+C+3*C^2+3*Ri*C+27*(3*Ri*C)^2*(3*C^2)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

local instance instNormedAddCommGroupContinuousLinearMapRealIdSpace_TransversePacketCoefficientBounds : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSpace_TransversePacketCoefficientBounds : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
local instance instNormedAddCommGroupPotentialField_TransversePacketCoefficientBounds : NormedAddCommGroup PotentialField := inferInstance
local instance instNormedSpaceRealPotentialField_TransversePacketCoefficientBounds : NormedSpace ℝ PotentialField := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatTPotentialField_TransversePacketCoefficientBounds : NormedAddCommGroup C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatTPotentialField_TransversePacketCoefficientBounds : NormedSpace ℝ C(Icc (0 : ℝ) D.T,PotentialField) := inferInstance
local instance : NormedAddCommGroup (Space →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Space →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup NormalField := inferInstance
local instance : NormedSpace ℝ NormalField := inferInstance
local instance : NormedAddCommGroup C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
local instance : NormedSpace ℝ C(Icc (0 : ℝ) D.T,NormalField) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionSpace_TransversePacketCoefficientBounds : NormedAddCommGroup (Space →ᵇ Space) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionSpace_TransversePacketCoefficientBounds : NormedSpace ℝ (Space →ᵇ Space) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatTBoundedContinuousFunctionSpace_TransversePacketCoefficientBounds : NormedAddCommGroup C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatTBoundedContinuousFunctionSpace_TransversePacketCoefficientBounds : NormedSpace ℝ C(Icc (0 : ℝ) D.T,Space →ᵇ Space) := inferInstance

/-- All four coefficients used in C and C_t follow from the original F⁻¹ and M bounds. -/
theorem corrector_coefficient_bounds R C Ri (hR : 0 ≤ R) (hC : 0 ≤ C) (hRi : 0 ≤ Ri)
    (hInv : 2*gramCost D.normalLower C 1*(R+1) ≤ Ri)
    (hI : ∀ n t x, ‖iteratedFDeriv ℝ n (D.FInv.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant R 0 n)
    (hM : ∀ n t x, ‖iteratedFDeriv ℝ n (D.M.field t : Space → Space →L[ℝ] Space) x‖ ≤
      C*majorant R 0 n) :
    0 ≤ correctorCoefficientRadius R Ri ∧ 0 ≤ correctorCoefficientAmplitude C Ri ∧
    ∀ n a,
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n ∧
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        correctorCoefficientAmplitude C Ri*majorant (correctorCoefficientRadius R Ri) 0 n := by
  let Rc := correctorCoefficientRadius R Ri
  let Cc := correctorCoefficientAmplitude C Ri
  have hRc : 0 ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; positivity
  have hRR : R ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hIR : 4*Ri ≤ Rc := by dsimp [Rc,correctorCoefficientRadius]; linarith
  have hN : 0 ≤ 3*Ri*C := by positivity
  have hD : 0 ≤ 3*C^2 := by positivity
  have hDt : 0 ≤ 27*(3*Ri*C)^2*(3*C^2) := by positivity
  have hC0 : C ≤ Cc := by dsimp [Cc,correctorCoefficientAmplitude]; linarith
  have hCT : 27*(3*Ri*C)^2*(3*C^2) ≤ Cc := by grind [correctorCoefficientAmplitude]
  have hIb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.FInv.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hI n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hMb (n : ℕ) (a : Space) :
      ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ C*majorant Rc 0 n :=
    (D.M.norm_iteratedFDeriv_translation_le n (C*majorant R 0 n)
      (mul_nonneg hC (majorant_nonneg R hR 0 n)) (hM n) a).trans
        (mul_le_mul_of_nonneg_left (majorant_radius_mono R Rc hR hRR 0 n) hC)
  have hA (n : ℕ) (t : Icc (0 : ℝ) D.T) (x : Space) :
      ‖iteratedFDeriv ℝ n (D.normal.field t : Space → Space) x‖ ≤ C*majorant R 0 n :=
    normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n (C*majorant R 0 n) (hI n) t x
  refine ⟨hRc,(show 0 ≤ Cc by dsimp [Cc,correctorCoefficientAmplitude]; positivity),fun n a => ?_⟩
  have hmj := majorant_nonneg Rc hRc 0 n
  exact ⟨(hIb n a).trans (mul_le_mul_of_nonneg_right hC0 hmj),
    ((fun n a ↦ show ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤ (3*C^2)*majorant Rc 0 n by simpa [pow_two, mul_assoc] using D.inverseDerivative_bound Rc C C hRc hC hC hIb hMb n a) n a).trans (mul_le_mul_of_nonneg_right (by dsimp [Cc,correctorCoefficientAmplitude]; linarith : 3*C^2 ≤ Cc) hmj),
    ((fun n a ↦ (((potentialCoefficient_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
        R C Ri hR hC hInv hA n a).trans
          (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)) : ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialCoefficientPath) a‖ ≤
        (3*Ri*C)*majorant Rc 0 n)) n a).trans (mul_le_mul_of_nonneg_right (show 3*Ri*C ≤ Cc by dsimp [Cc,correctorCoefficientAmplitude]; linarith) hmj),
    ((fun n a ↦ ((potentialTimePath_bound D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower
        D.normalDerivative_orbit Rc (3*Ri*C) (3*C^2) hRc hN hD (fun n a ↦ (((normalFunctional_translation_bound D.normal D.normalLower D.normalLower_pos D.normal_lower
            R C Ri hR hC hInv hA n a).trans
              (mul_le_mul_of_nonneg_left (majorant_radius_mono (4*Ri) Rc (by positivity) hIR 0 n) hN)) : ‖iteratedFDeriv ℝ n (translateCoefficientPath
          (normalFunctional D.normal D.normalLower D.normalLower_pos D.normal_lower)) a‖ ≤
            (3*Ri*C)*majorant Rc 0 n)) (fun n a ↦ show ‖iteratedFDeriv ℝ n (translateCoefficientPath D.normalDerivative) a‖ ≤ (3*C^2)*majorant Rc 0 n by simpa [pow_two, mul_assoc] using D.normalDerivative_bound Rc C C hRc hC hC hIb hMb n a) n a) : ‖iteratedFDeriv ℝ n (translateCoefficientPath D.potentialDerivative) a‖ ≤
        (27*(3*Ri*C)^2*(3*C^2))*majorant Rc 0 n)) n a).trans (mul_le_mul_of_nonneg_right hCT hmj)⟩

end EulerTransversePacketProvider.Data
