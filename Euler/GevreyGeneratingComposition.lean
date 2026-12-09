module

public import Euler.GevreyFlowBootstrap
public import Euler.GevreyGeneratingAlgebra
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Init.Omega.Logic
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! The finite Gevrey-two generating sum obeys an actual composition
estimate.  In contrast to replacing all jets by one order-dependent bound,
this estimate retains the finite sum of the inner derivatives. -/

noncomputable section

open scoped BigOperators ContDiff Polynomial

namespace EulerGevreyGeneratingComposition
open scoped BigOperators ContDiff Polynomial

open EulerGevreyComposition EulerGevreyGeneratingAlgebra

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def normalizedJet (P : FormalMultilinearSeries ℝ E F) (n : ℕ) : ℝ :=
  ‖P n‖/(n.factorial : ℝ)^2

def generatingSum (P : FormalMultilinearSeries ℝ E F) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, normalizedJet P n*z^n

/-- The nonlinear generating-function bound needed for the small-flow
bootstrap.  The inner generating sum is retained without a radius loss. -/
theorem generatingSum_taylorComp_le
    (P : FormalMultilinearSeries ℝ E F) (Q : FormalMultilinearSeries ℝ F G)
    N B R z (hB : 0 ≤ B) (hR : 0 ≤ R) (hz : 0 ≤ z)
    (hQ : ∀ j ∈ Icc 1 N, ‖Q j‖ ≤ B*R^j*(j.factorial : ℝ)^2)
    (hsmall : R*generatingSum P N z < 1) :
    generatingSum (Q.taylorComp P) N z ≤
      B*(R*generatingSum P N z)/(1-R*generatingSum P N z) := by
  have hP (j : ℕ) : ‖P j‖ = (j.factorial : ℝ)^2*normalizedJet P j := by
    unfold normalizedJet
    field_simp
  have hb : ∀ j ∈ Icc 1 N, 0 ≤ B*R^j :=
    fun j _ => mul_nonneg hB (pow_nonneg hR j)
  have he := (fun P Q
      N (a b : ℕ → ℝ)
      (ha : ∀ j ∈ Icc 1 N, 0 ≤ a j)
      (hb : ∀ j ∈ Icc 1 N, 0 ≤ b j)
      (hP : ∀ j ∈ Icc 1 N, ‖P j‖ ≤ (j.factorial : ℝ)^2*a j)
      (hQ : ∀ j ∈ Icc 1 N, ‖Q j‖ ≤ (j.factorial : ℝ)^2*b j)
      z (hz : 0 ≤ z) ↦ show (∑ n ∈ Icc 1 N, ‖Q.taylorComp P n‖/(n.factorial : ℝ)^2*z^n) ≤
        (jetPolynomial N b).eval ((jetPolynomial N a).eval z) by
      let p := jetPolynomial N a
      let q := jetPolynomial N b
      have hpc : NonnegativeCoefficients p := jetPolynomial_nonnegative N a ha
      have hqc : NonnegativeCoefficients q := jetPolynomial_nonnegative N b hb
      calc
        _ ≤ ∑ n ∈ Icc 1 N, (q.comp p).coeff n*z^n := by
          apply sum_le_sum
          intro n hn
          obtain ⟨hn0,hnN⟩ := mem_Icc.1 hn
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz n)
          apply (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)^2)).2
          have he := (fun P Q
          (p q : ℝ[X]) (hp0 : p.coeff 0 = 0)
          (hp : NonnegativeCoefficients p) (hq : NonnegativeCoefficients q)
          n hn
          (hP : ∀ j, 0 < j → j ≤ n → ‖P j‖ ≤ (j.factorial : ℝ)^2*p.coeff j)
          (hQ : ∀ j, 0 < j → j ≤ n → ‖Q j‖ ≤ (j.factorial : ℝ)^2*q.coeff j) ↦ show ‖Q.taylorComp P n‖ ≤ (n.factorial : ℝ)^2*(q.comp p).coeff n by
              calc
                _ ≤ ∑ c, ‖Q.compAlongOrderedFinpartition P c‖ := norm_sum_le _ _
                _ ≤ ∑ c, (n.factorial : ℝ)*
                    (((c.length.factorial : ℝ)*q.coeff c.length)*
                      ∏ i, ((c.partSize i).factorial : ℝ)*p.coeff (c.partSize i)) :=
                  sum_le_sum fun c _ => (fun c ↦ show ‖Q.compAlongOrderedFinpartition P c‖ ≤ (n.factorial : ℝ)*
                    (((c.length.factorial : ℝ)*q.coeff c.length)*
                      ∏ i, ((c.partSize i).factorial : ℝ)*p.coeff (c.partSize i)) by
                      calc
                        _ ≤ ‖Q c.length‖*∏ i, ‖P (c.partSize i)‖ :=
                          c.norm_compAlongOrderedFinpartition_le _ _
                        _ ≤ ((c.length.factorial : ℝ)^2*q.coeff c.length)*
                            ∏ i, ((c.partSize i).factorial : ℝ)^2*p.coeff (c.partSize i) := by
                          apply mul_le_mul (hQ _ (c.length_pos hn) c.length_le)
                          · exact prod_le_prod (fun i _ => norm_nonneg _)
                              (fun i _ => hP _ (c.partSize_pos i) (c.partSize_le i))
                          · exact prod_nonneg (fun i _ => norm_nonneg _)
                          · exact mul_nonneg (sq_nonneg _) (hq _)
                        _ = ((c.length.factorial : ℝ)*factorialProduct c)*
                            (((c.length.factorial : ℝ)*q.coeff c.length)*
                              ∏ i, ((c.partSize i).factorial : ℝ)*p.coeff (c.partSize i)) := by
                          simp only [factorialProduct, prod_mul_distrib, prod_pow]
                          ring
                        _ ≤ _ := mul_le_mul_of_nonneg_right (partition_factorial_le c)
                          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq _))
                            (prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hp _)))) c
                _ = (n.factorial : ℝ)*((n.factorial : ℝ)*(q.comp p).coeff n) := by
                  rw [← mul_sum, comp_coefficient p q hp0 n]
                _ = _ := by ring) P Q p q
            (jetPolynomial_zero N a) hpc hqc n (by omega)
            (fun j hj hjn => by
              have hjN : j ∈ Icc 1 N := mem_Icc.2 ⟨hj,hjn.trans hnN⟩
              simpa only [p, jetPolynomial_coeff_of_mem N a j hjN] using hP j hjN)
            (fun j hj hjn => by
              have hjN : j ∈ Icc 1 N := mem_Icc.2 ⟨hj,hjn.trans hnN⟩
              simpa only [q, jetPolynomial_coeff_of_mem N b j hjN] using hQ j hjN)
          simpa only [mul_comm] using he
        _ ≤ (q.comp p).eval z :=
          coefficient_sum_le_eval (q.comp p) (nonnegative_comp hpc hqc) _ z hz
        _ = _ := by simp only [Polynomial.eval_comp, p, q]) P Q N (normalizedJet P) (B*R^·)
    (fun j _ => by unfold normalizedJet; positivity) hb
    (fun j _ => (hP j).le)
    (fun j hj => by simpa only [mul_comm, mul_left_comm] using hQ j hj) z hz
  change generatingSum (Q.taylorComp P) N z ≤ _ at he
  rw [(jetPolynomial_eval N (normalizedJet P) z : (jetPolynomial N (normalizedJet P)).eval z = generatingSum P N z), jetPolynomial_eval] at he
  have hA := geom_sum_Ico_le_of_lt_one (m := 1) (n := N+1) (mul_nonneg hR ((sum_nonneg fun n _ => mul_nonneg (by unfold normalizedJet; positivity) (pow_nonneg hz n) : 0 ≤ generatingSum P N z)) : 0 ≤ R*generatingSum P N z) hsmall
  rw [(show Ico 1 (N+1) = Icc 1 N by
      ext n
      simp only [mem_Ico, mem_Icc]
      omega), pow_one] at hA
  calc
    _ ≤ ∑ j ∈ Icc 1 N, (B*R^j)*generatingSum P N z^j := he
    _ = B*∑ j ∈ Icc 1 N, (R*generatingSum P N z)^j := by
      simp only [mul_sum, mul_pow, mul_assoc]
    _ ≤ B*((R*generatingSum P N z)/(1-R*generatingSum P N z)) :=
      mul_le_mul_of_nonneg_left hA hB
    _ = _ := by ring

end EulerGevreyGeneratingComposition
