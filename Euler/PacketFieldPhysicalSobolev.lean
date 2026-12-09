module

public import Euler.PhysicalL2Scaling
public import Euler.PacketFieldGraphBounds
public import Euler.FieldTowerPhysicalL2
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-! Fixed physical Sobolev bounds from the genuine all-order cylinder
word bounds. The constants are finite polynomials at each fixed order;
the oscillating phase costs only the indicated power of its frequency. -/

noncomputable section


open scoped ContDiff

namespace EulerPhysicalL2Scaling
open scoped ContDiff

open Finset MeasureTheory EulerSmoothLimit

def derivativeSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (f : Space → V) : ℝ :=
  ∑ n ∈ range (m+1), lpNorm (iteratedFDeriv ℝ n f) 2 volume

def jetPolynomial (R : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range (m+1), R^n*(n.factorial : ℝ)^2

theorem jetPolynomial_nonneg R (hR : 0 ≤ R) m :
    0 ≤ jetPolynomial R m := by
  unfold jetPolynomial
  positivity

def physicalDerivativeCost (P R C : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range (m+1), (4*C)^n*sqrt (2/P+2*P)*jetPolynomial R (n+1)

theorem physicalDerivativeCost_nonneg P R C (hR : 0 ≤ R) (hC : 0 ≤ C) m :
    0 ≤ physicalDerivativeCost P R C m := by
  apply sum_nonneg
  intro n _
  exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (sqrt_nonneg _))
    (jetPolynomial_nonneg R hR _)

end EulerPhysicalL2Scaling

namespace EulerPacketCylinderField.Field
open scoped ContDiff

open Set Finset MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerPacketProfileRecursion
  EulerLpCylinderTranslation EulerParameterWordGevrey EulerCylinderPhysicalTensor
  EulerPhysicalL2Scaling EulerGevrey

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

theorem WordBound.slice_word_le (hG : G.WordBound q R A d)
    t n :
    wordSum standardDirection (fun a => translate P a (G.path t)) n 0 ≤
      A*majorant R d n := by
  exact (show wordSum standardDirection (fun a => translate P a (G.path t)) n 0 ≤
      wordSum standardDirection (fun a => pathTranslate P a G.path) n 0 by
      apply sum_le_sum
      intro w _
      simp only [path_word_evaluation P G.path G.orbit w t]
      exact ContinuousMap.norm_coe_le_norm _ t).trans ((show wordSum standardDirection (fun a => pathTranslate P a G.path) n 0 ≤
      block standardDirection q (fun a => pathTranslate P a G.path) n 0 by
      rw [block_eq_sum_levels standardDirection q _ G.orbit]
      simpa [Nat.add_zero] using (single_le_sum (s := range (q+1))
          (f := fun j => wordSum standardDirection (fun a => pathTranslate P a G.path) (n+j) 0)
          (fun j _ => wordSum_nonneg _ _ _ _) (show 0 ∈ range (q+1) by simp))).trans (hG n))

theorem raw_graph_tensor_memLp (G : Field P T raw) (t : Icc (0 : ℝ) T)
    k m n :
    MemLp (iteratedFDeriv ℝ n (fun x => raw (t,(x,k*inner ℝ m x)))) 2 volume := by
  rw [G.raw_graph_eq_pointField]
  exact G.toFieldTower.physicalTensor_memLp k m n t

theorem WordBound.scaled_graph_derivativeSum_le (hG : G.WordBound q R A 0)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (t : Icc (0 : ℝ) T)
    ell (hell : 0 < ell) (hell1 : ell ≤ 1)
    k (m : Space) C K (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hfrequency : frequencyFactor k m ≤ C*K) s :
    derivativeSum s (scale ell (fun x => raw (t,(x,k*inner ℝ m x)))) ≤
      (ell⁻¹)^s*K^s*A*physicalDerivativeCost P R C s := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  unfold derivativeSum physicalDerivativeCost
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hns : n ≤ s := by have := mem_range.1 hn; omega
  have hJ := jetPolynomial_nonneg R hR (n+1)
  have hf0 := frequencyFactor_nonneg k m
  have hB : 0 ≤ (4 : ℝ)^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1)) := by positivity
  apply ((lpNorm_scale_jet_le ell hell hell1 _ (G.raw_graph_contDiff t k m) n
      (G.raw_graph_tensor_memLp t k m n)).trans (mul_le_mul_of_nonneg_left (((fun hG
      (t : Icc (0 : ℝ) T) k m n ↦ show lpNorm (iteratedFDeriv ℝ n (fun x => raw (t,(x,k*inner ℝ m x)))) 2 volume ≤
        frequencyFactor k m^n*4^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1)) by
      rw [G.raw_graph_eq_pointField]
      change lpNorm (iteratedFDeriv ℝ n (G.toFieldTower.physicalPointField k m t)) 2 volume ≤ _
      rw [(show lpNorm (iteratedFDeriv ℝ n (G.toFieldTower.physicalPointField k m t)) 2 volume =
          ‖G.toFieldTower.physicalTensorValue k m n t‖ by
          simp only [Lp.norm_def, eLpNorm_congr_ae (G.toFieldTower.physicalTensorValue_ae k m n t), toReal_eLpNorm (G.toFieldTower.physicalTensor_memLp k m n t).aestronglyMeasurable])]
      exact (G.toFieldTower.physicalTensorValue_norm_le k m n t).trans
        (mul_le_mul_of_nonneg_left (((fun hG
          t s ↦ show ‖G.toFieldTower.realization s t‖ ≤ A*jetPolynomial R s by
            apply (sobolev_norm_le_baseSize P s (G.path t) (path_evaluation_smooth P G.path G.orbit t)).trans
            change (∑ n ∈ range (s+1), wordSum standardDirection
              (fun a => translate P a (G.path t)) n 0) ≤ _
            rw [jetPolynomial,mul_sum]
            apply sum_le_sum
            intro n _
            simpa [majorant,Nat.add_zero,mul_assoc] using hG.slice_word_le t n) hG) t (n+1))
          (mul_nonneg (mul_nonneg (pow_nonneg (frequencyFactor_nonneg k m) n)
            (by positivity)) (sqrt_nonneg _)))) hG) t k m n) (pow_nonneg (inv_nonneg.2 hell.le) n))).trans
  calc
    _ = ((ell⁻¹)^n*frequencyFactor k m^n)*
        (4^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) := by ring
    _ ≤ ((ell⁻¹)^s*(C*K)^n)*
        (4^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ hell).2 hell1 : 1 ≤ ell⁻¹) hns) (pow_le_pow_left₀ hf0 hfrequency n) (pow_nonneg hf0 n) (pow_nonneg (inv_nonneg.2 hell.le) s)) hB
    _ = ((ell⁻¹)^s*C^n*K^n)*
        (4^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) := by rw [mul_pow]; ring
    _ ≤ ((ell⁻¹)^s*C^n*K^s)*
        (4^n*sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hns)
          (mul_nonneg (pow_nonneg (inv_nonneg.2 hell.le) s) (pow_nonneg hC n))) hB
    _ = _ := by rw [mul_pow]; ring

end EulerPacketCylinderField.Field
