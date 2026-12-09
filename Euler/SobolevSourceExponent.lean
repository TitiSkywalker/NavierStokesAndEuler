module

public import Euler.SmoothL2Gevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The fixed physical Sobolev order costs a polynomial in the Gevrey
radius. Explicit coarse powers leave room for the source exponent
C*=10(s+2), including the sum of all three particle-map fields. -/

noncomputable section

namespace EulerSobolevSourceExponent

open Finset EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerParameterWordGevrey EulerMeanClassicalWordBounds EulerPacketParentLabelBounds

def fixedCost (q : ℕ) : ℝ := (2 : ℝ)^q*∑ j ∈ range (q+1), (j.factorial : ℝ)^2

theorem coefficient_radius_le k R (hk : 12 ≤ k) (hR : R ≤ k^5) :
    sobolevCoefficientRadius (Fin 3) R ≤ k^6 := by
  rw [(show sobolevCoefficientRadius (Fin 3) R = 12*R by
      norm_num [sobolevCoefficientRadius]
      ring)]
  calc
    12*R ≤ 12*k^5 := mul_le_mul_of_nonneg_left hR (by norm_num)
    _ ≤ k*k^5 := mul_le_mul_of_nonneg_right hk (pow_nonneg (by linarith) 5)
    _ = k^6 := by ring

theorem source_triple_classical_bound q (A B C : SmoothL2Field Space) k M R
    (hk : 12 ≤ k) (hcost : fixedCost q ≤ k) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hMb : M ≤ k^6) (hRb : R ≤ k^5)
    (hA : A.HasJetBound M R) (hB : B.HasJetBound M R) (hC : C.HasJetBound M R) n :
    classicalBlockSize direction q A.toLp A.translation_contDiff n+
      classicalBlockSize direction q B.toLp B.translation_contDiff n+
      classicalBlockSize direction q C.toLp C.translation_contDiff n ≤
        (k^(10*(q+2)))^(n+1)*(n.factorial : ℝ)^2 := by
  have h := (fun C 
   hC (hCb : C ≤ k^6) ↦ show 3*sobolevCoefficientAmplitude (Fin 3) q R C ≤ k^(10*(q+2)) ∧
   sobolevCoefficientRadius (Fin 3) R ≤ k^(10*(q+2)) by
      have hk0 : 0 ≤ k := by linarith
      have hk1 : 1 ≤ k := by linarith
      constructor
      · calc
          _ ≤ 3*k^(6*q+7) := mul_le_mul_of_nonneg_left
            ((fun _hC ↦ show sobolevCoefficientAmplitude (Fin 3) q R C ≤ k^(6*q+7) by
                have hr0 := sobolevCoefficientRadius_nonneg (ι := Fin 3) R hR
                calc
                  _ ≤ (2 : ℝ)^q*k^6*(k^(6*q)*∑ j ∈ range (q+1), (j.factorial : ℝ)^2) := by
                    unfold sobolevCoefficientAmplitude
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hCb (by positivity)) (show (∑ j ∈ range (q+1), sobolevCoefficientRadius (Fin 3) R^j*(j.factorial : ℝ)^2) ≤
                    k^(6*q)*(∑ j ∈ range (q+1), (j.factorial : ℝ)^2) by
                        rw [mul_sum]
                        exact sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_right ((fun j hj ↦ show sobolevCoefficientRadius (Fin 3) R^j ≤ k^(6*q) by
                            calc
                              _ ≤ (k^6)^j := pow_le_pow_left₀ hr0 (coefficient_radius_le k R hk hRb) j
                              _ = k^(6*j) := (pow_mul k 6 j).symm
                              _ ≤ k^(6*q) := pow_le_pow_right₀ (show 1 ≤ k by linarith) (Nat.mul_le_mul_left 6 (Nat.le_of_lt_succ (mem_range.1 hj) : j ≤ q))) j hj') (sq_nonneg _)))
                      (by positivity) (by positivity)
                  _ = fixedCost q*k^(6*q+6) := by
                    rw [show 6*q+6 = 6+6*q by omega,pow_add]
                    unfold fixedCost
                    ring
                  _ ≤ k*k^(6*q+6) := mul_le_mul_of_nonneg_right hcost (pow_nonneg (show 0 ≤ k by linarith) _)
                  _ = k^(6*q+7) := by
                    rw [show 6*q+7 = (6*q+6)+1 by omega,pow_succ]
                    ring) hC) (by norm_num)
          _ ≤ k*k^(6*q+7) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hk0 _)
          _ = k^(6*q+8) := by rw [show 6*q+8=(6*q+7)+1 by omega,pow_succ]; ring
          _ ≤ k^(10*(q+2)) := pow_le_pow_right₀ hk1 (by omega)
      · exact (coefficient_radius_le k R hk hRb).trans (pow_le_pow_right₀ hk1 (by omega))) M hM hMb
  exact (fun J
   hcost
   (hD : sobolevCoefficientRadius (Fin 3) R ≤ J) ↦ show classicalBlockSize direction q A.toLp A.translation_contDiff n+
   classicalBlockSize direction q B.toLp B.translation_contDiff n+
   classicalBlockSize direction q C.toLp C.translation_contDiff n ≤ J^(n+1)*(n.factorial : ℝ)^2 by
      have hd (i : Fin 3) : ‖direction i‖ ≤ 1 := by simp [direction]
      have hr0 := sobolevCoefficientRadius_nonneg (ι := Fin 3) R hR
      calc
        _ ≤ (3*sobolevCoefficientAmplitude (Fin 3) q R M)*
            sobolevCoefficientRadius (Fin 3) R^n*(n.factorial : ℝ)^2 :=
          (add_le_add (add_le_add (classicalBlockSize_of_jet_bound direction hd q A M R hM hR hA n) (classicalBlockSize_of_jet_bound direction hd q B M R hM hR hB n)) (classicalBlockSize_of_jet_bound direction hd q C M R hM hR hC n)).trans_eq (by ring)
        _ ≤ J*J^n*(n.factorial : ℝ)^2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcost (pow_le_pow_left₀ hr0 hD n) (pow_nonneg hr0 n) (hr0.trans hD : 0 ≤ J)) (sq_nonneg _)
        _ = _ := by rw [pow_succ]; ring) _ h.1 h.2

end EulerSobolevSourceExponent
