module

public import Euler.OrdinaryWordConstraints
public import Euler.OrdinaryH3Commutator
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! The genuine spatial H³ difference-energy estimate for ordinary Euler.
The pressure term vanishes exactly. The constant uses only the reference
H⁴ norm and the H³ norm of the difference. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Finset
open scoped ContDiff

theorem wordField_neg (A : SmoothL2Field Space) {n} (w : Fin n → Fin 3) :
    wordField (fieldNeg A) w=fieldNeg (wordField A w) := wordField_map _ A w

def differenceRhs (U W P : SmoothL2Field Space) : SmoothL2Field Space :=
  fieldNeg (addField (addField (advectionField (addField U W) W) (advectionField W U)) P)

theorem differenceRhs_field U W P x :
    (differenceRhs U W P).field x =
      -fderiv ℝ W.field x (U.field x+W.field x)-fderiv ℝ U.field x (W.field x)-P.field x := by
  simp [differenceRhs,fieldNeg_field,addField_field,advectionField_field]
  abel

theorem differenceRhs_pairing (U W P : SmoothL2Field Space)
    (hdiv : ∀ x, divergence (addField U W).field x=0)
    (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n} (w : Fin n → Fin 3) :
    ⟪(wordField W w).toLp,(wordField (differenceRhs U W P) w).toLp⟫_ℝ =
      -⟪(transportCommutator (addField U W) W w).toLp,(wordField W w).toLp⟫_ℝ-
        ⟪(wordField (advectionField W U) w).toLp,(wordField W w).toLp⟫_ℝ := by
  simp [differenceRhs,wordField_neg,wordField_add,toLp_fieldNeg,toLp_addField,
    inner_neg_right,inner_add_right]
  rw [(show ⟪(wordField W w).toLp,(wordField (advectionField (addField U W) W) w).toLp⟫_ℝ =
      ⟪(transportCommutator (addField U W) W w).toLp,(wordField W w).toLp⟫_ℝ by
      rw [real_inner_comm,transportCommutator,toLp_fieldSub,inner_sub_left,
        advection_inner_zero (addField U W) (wordField W w) hdiv,sub_zero]),(show ⟪(wordField W w).toLp,(wordField P w).toLp⟫_ℝ=0 by
      rw [real_inner_comm]
      exact word_pressure_pairing_zero P W hP hW w),real_inner_comm (wordField W w).toLp (wordField (advectionField W U) w).toLp]
  ring

def energyProduction (W Q : SmoothL2Field Space) : ℝ :=
  2*(∑ n ∈ range 4, ∑ w : Fin n → Fin 3, ⟪(wordField W w).toLp,(wordField Q w).toLp⟫_ℝ)

theorem difference_energy_bound (U W P : SmoothL2Field Space) M
    (hU : WordBound 4 M U)
    (hdiv : ∀ x, divergence (addField U W).field x=0)
    (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    energyProduction W (differenceRhs U W P) ≤
      3600*h3ProductConstant*(M+Real.sqrt (wordEnergy 3 W))*wordEnergy 3 W := by
  let X := Real.sqrt (wordEnergy 3 W)
  apply (mul_le_mul_of_nonneg_left (show (∑ n ∈ range 4, ∑ w,
      ⟪(wordField W w).toLp,(wordField (differenceRhs U W P) w).toLp⟫_ℝ) ≤
        40*(45*h3ProductConstant*(M+X)*X^2) by
      calc
        _ ≤ ∑ n ∈ range 4, ∑ _w, 45*h3ProductConstant*(M+X)*X^2 := by
          apply sum_le_sum
          intro n hn
          exact sum_le_sum (fun w _ => (fun (U W P : SmoothL2Field Space) (M X : ℝ)
          (hU : WordBound 4 M U) (hWb : WordBound 3 X W)
          (hdiv : ∀ x, divergence (addField U W).field x=0)
          (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
          {n : ℕ} (hn : n ≤ 3) (w : Fin n → Fin 3) ↦ show ⟪(wordField W w).toLp,(wordField (differenceRhs U W P) w).toLp⟫_ℝ ≤
          45*h3ProductConstant*(M+X)*X^2 by
              have hM := wordBound_nonneg hU
              have hX := wordBound_nonneg hWb
              have hC := h3ProductConstant_nonneg
              have hD : (2 : ℝ)^n ≤ 8 := by
                have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
                norm_num at h ⊢
                exact h
              rw [differenceRhs_pairing U W P hdiv hW hP w]
              calc
                _ ≤ |⟪(transportCommutator (addField U W) W w).toLp,(wordField W w).toLp⟫_ℝ|+
                    |⟪(wordField (advectionField W U) w).toLp,(wordField W w).toLp⟫_ℝ| := by
                  linarith [neg_le_abs ⟪(transportCommutator (addField U W) W w).toLp,(wordField W w).toLp⟫_ℝ,
                    neg_le_abs ⟪(wordField (advectionField W U) w).toLp,(wordField W w).toLp⟫_ℝ]
                _ ≤ ‖(transportCommutator (addField U W) W w).toLp‖*‖(wordField W w).toLp‖+
                    ‖(wordField (advectionField W U) w).toLp‖*‖(wordField W w).toLp‖ :=
                  add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                _ = (‖(transportCommutator (addField U W) W w).toLp‖+
                    ‖(wordField (advectionField W U) w).toLp‖)*‖(wordField W w).toLp‖ := by ring
                _ ≤ (45*h3ProductConstant*(M+X)*X)*X :=
                  mul_le_mul ((add_le_add ((transportCommutator_bound (addField U W) W (M+X) X ((fun {s : ℕ} {M N : ℝ} {A B : SmoothL2Field Space}
                      (hA : WordBound s M A) (hB : WordBound s N B) ↦ show WordBound s (M+N) (addField A B) by
                      intro n hn w
                      rw [wordField_add,toLp_addField]
                      apply (norm_add_le _ _).trans (add_le_add (hA n hn w) (hB n hn w))) (wordBound_mono hU (by norm_num : 3 ≤ 4)) hWb) hWb hn w).trans
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (show 3*((2 : ℝ)^n-1) ≤ 21 by linarith) hC) (add_nonneg hM hX : 0 ≤ M+X)) hX) : ‖(transportCommutator (addField U W) W w).toLp‖ ≤
                      21*h3ProductConstant*(M+X)*X) (show ‖(wordField (advectionField W U) w).toLp‖ ≤
                      24*h3ProductConstant*(M+X)*X by
                        apply (source_advection_outer W U X M hWb hU hn w).trans
                        calc
                          _ ≤ 24*h3ProductConstant*X*M := mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 3*(2 : ℝ)^n ≤ 24 by linarith) hC) hX) hM
                          _ = 24*h3ProductConstant*M*X := by ring
                          _ ≤ _ := mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hX) (by positivity)) hX)).trans_eq (by ring) : ‖(transportCommutator (addField U W) W w).toLp‖+
                  ‖(wordField (advectionField W U) w).toLp‖ ≤
                    45*h3ProductConstant*(M+X)*X) (hWb n hn w) (norm_nonneg _) (by positivity)
                _ = _ := by ring) U W P M X hU
            (wordBound_sqrt_energy 3 W) hdiv hW hP (by have := mem_range.1 hn; omega) w)
        _ = _ := by norm_num [sum_range_succ]; ring) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  change 2*(40*(45*h3ProductConstant*(M+X)*X^2)) =
    3600*h3ProductConstant*(M+X)*wordEnergy 3 W
  rw [← (Real.sq_sqrt (wordEnergy_nonneg 3 W) : X^2=wordEnergy 3 W)]
  ring

end EulerOrdinarySobolev
