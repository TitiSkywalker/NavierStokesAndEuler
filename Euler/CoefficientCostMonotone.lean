module

public import Euler.PolynomialCostMajorant
public import Euler.CoefficientJetPressureBounds
public import Euler.ParameterSobolevCostMonotone
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Polynomial

@[expose] public section

/-! Joint monotonicity and genuine polynomial formulas for fixed-order
coefficient and pressure constants. These give uniform parent-scale bounds. -/

noncomputable section

namespace EulerParameterWordGevrey

open Finset

theorem sobolevCoefficientAmplitude_mono_all {ι} [Fintype ι]
    q {R C S D} (hR : 0 ≤ R) (hC : 0 ≤ C) (hRS : R ≤ S) (hCD : C ≤ D) :
    sobolevCoefficientAmplitude ι q R C ≤ sobolevCoefficientAmplitude ι q S D := by
  have hS : 0 ≤ S := hR.trans hRS
  have hD : 0 ≤ D := hC.trans hCD
  have hr := sobolevCoefficientRadius_nonneg (ι := ι) R hR
  unfold sobolevCoefficientAmplitude
  apply mul_le_mul
  · gcongr
  · apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (show sobolevCoefficientRadius ι R ≤ sobolevCoefficientRadius ι S by
        unfold sobolevCoefficientRadius
        gcongr) k) (sq_nonneg _)
  · grind [sum_nonneg, mul_nonneg, pow_nonneg, sq_nonneg]
  · positivity

def coefficientPolynomial (q : ℕ) (R C : Polynomial ℝ) : Polynomial ℝ :=
  (2 : Polynomial ℝ)^q*C*∑ k ∈ range (q+1), (16*R)^k*Polynomial.C ((k.factorial : ℝ)^2)

theorem coefficientPolynomial_eval q R C x :
    (coefficientPolynomial q R C).eval x =
      sobolevCoefficientAmplitude (Fin 4) q (R.eval x) (C.eval x) := by
  simp only [coefficientPolynomial,eval_mul,eval_pow,eval_ofNat,
    eval_finsetSum,eval_C,sobolevCoefficientAmplitude,sobolevCoefficientRadius,
    Fintype.card_fin,Nat.cast_ofNat,max_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
  congr 2
  funext k
  rw [show 16*R.eval x=4*(4*R.eval x) by ring]

end EulerParameterWordGevrey

namespace EulerCoefficientJetPressureBounds

theorem productCost_mono {B C} (hBC : B ≤ C) q : productCost B q ≤ productCost C q := by
  induction q with
  | zero => exact hBC
  | succ q ih =>
      simp [productCost]
      gcongr

theorem pressureCost_mono {c d B C} (hc : 0 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hci : c⁻¹ ≤ d⁻¹) (hBC : B ≤ C) q : pressureCost c B q ≤ pressureCost d C q := by
  have hC : 0 ≤ C := hB.trans hBC
  induction q with
  | zero => exact hci
  | succ q ih =>
      have hp := productCost_nonneg B hB q
      have hP := productCost_nonneg C hC q
      have hv := pressureCost_nonneg c B hc hB q
      have hV := pressureCost_nonneg d C hd hC q
      have hb := productCost_mono hBC q
      simp [pressureCost]
      gcongr

def productPolynomial (B : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => B
  | q+1 => B+8*productPolynomial B q

def pressurePolynomial (i B : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => i
  | q+1 => i+4*(pressurePolynomial i B q*(1+productPolynomial B q*pressurePolynomial i B q))

theorem productPolynomial_eval B q x :
    (productPolynomial B q).eval x=productCost (B.eval x) q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [productPolynomial,productCost,eval_add,
      eval_mul,eval_ofNat,ih]

theorem pressurePolynomial_eval i B q x :
    (pressurePolynomial i B q).eval x=pressureCost (i.eval x)⁻¹ (B.eval x) q := by
  induction q with
  | zero => simp [pressurePolynomial,pressureCost,inv_inv]
  | succ q ih => simp [pressurePolynomial,pressureCost,eval_add,
      eval_mul,eval_ofNat,eval_one,ih,productPolynomial_eval,inv_inv]

end EulerCoefficientJetPressureBounds
