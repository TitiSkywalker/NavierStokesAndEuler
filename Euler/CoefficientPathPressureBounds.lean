module

public import Euler.CoefficientJetPressureBounds
public import Euler.CoefficientPathWeightedBounds
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Euler.H6PressureConstants

@[expose] public section

/-! Actual coefficient-orbit bounds control the fixed H5/H6 pressure
constants uniformly over all higher jet truncations. -/

noncomputable section

namespace EulerCoefficientPath

open Set Finset ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMeanCoefficients EulerSpatialSobolevInverse EulerJetProductBounds
  EulerParameterWordGevrey EulerGevrey EulerCoefficientJetPressureBounds EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (A : C(K,Space →ᵇ Space →L[ℝ] Space))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
  (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
  (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) x‖ ≤ C*majorant Rc 0 n)

include hRc hC hb

theorem coefficientJet_base_bound s q r (hr : r ≤ q) t :
    boundLevel P (coefficientJet P A hA s t) r ≤ sobolevCoefficientAmplitude (Fin 4) q Rc C := by
  simpa [majorant,Nat.zero_add,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using (((fun {s : ℕ} {A : SmoothCoefficient P}
      (J : CoefficientJet P standardDirection s A) ↦ show boundLevel P J r ≤ EulerH6Pressure.coefficientBlock P J q 0 by
         let S := ∑ k ∈ range (q+1),boundLevel P J k
         simpa [EulerH6Pressure.coefficientBlock,Nat.zero_add,S] using (show boundLevel P J r ≤ S by
             exact single_le_sum (f := fun k => boundLevel P J k)
               (fun k _ => boundLevel_nonneg (n := k) J)
               (show r ∈ range (q+1) from mem_range.2 (by omega))).trans (show S ≤ (2 : ℝ)^q*S by simpa [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ)^q) (sum_nonneg (fun k _ => boundLevel_nonneg J) : 0 ≤ S))) (coefficientJet P A hA s t)).trans
       (coefficientJet_block_bound P A hA s q Rc C hRc hC hb 0 t))

theorem coefficientJet_restrictedPressure_bound s q b hq (hqb : q ≤ b)
    c (hc : 0 < c) t :
    (EulerH6Pressure.CoefficientJet.restrict (coefficientJet P A hA s t) q hq).pressureConstant c ≤
      pressureCost c (sobolevCoefficientAmplitude (Fin 4) b Rc C) q := by
  apply TreeBound.pressureConstant_le _ c hc (sobolevCoefficientAmplitude_nonneg b Rc C hRc hC)
  apply treeBound_of_levels
  intro r hr
  rw [EulerH6Pressure.coefficient_restrict_level P (coefficientJet P A hA s t) hq hr]
  exact coefficientJet_base_bound P A hA Rc C hRc hC hb s b r (hr.trans hqb) t

end EulerCoefficientPath
