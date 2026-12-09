module

public import Euler.ExternalScalarCommutator
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! The actual external transport commutator and its cutoff-independent Gevrey radius-loss estimate. -/

noncomputable section

namespace EulerExternalTransportCommutator

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear EulerBaseTransportCommutator
  EulerExternalScalarCommutator EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights EulerLiftedCurl
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- Actual coordinate words commute with each constant-direction derivative of a smooth field. -/
theorem word_derivative_comm {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n} (w : Fin n → Fin 4) a (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (fieldDerivative period a f) =
      fieldDerivative period a (iteratedFieldDerivative period w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w)]
    funext x
    exact fieldDerivatives_commute period _ _ _ (iteratedFieldDerivative_smooth period (Fin.tail w) f hf) x

/-- The literal external transport commutator D^w(b·∇e)−b·∇D^w e. -/
def transportCommutator {n : ℕ} (w : Fin n → Fin 4)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3) : LiftDomain period → Vector3 :=
  iteratedFieldDerivative period w (transportField period 3 b e) -
    transportField period 3 b (iteratedFieldDerivative period w e)

omit [Fact (0 < period)] in
/-- The actual transport commutator is exactly the sum of the scalar multiplication commutators. -/
theorem transportCommutator_eq_sum {n} (w : Fin n → Fin 4)
    b e
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x)) :
    transportCommutator period w b e = ∑ i,
      scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e) := by
  unfold transportCommutator transportField
  simp only [word_sum period univ (fun i => fun x => b x i • fieldDerivative period (standardDirection i) e x) (fun i _ x => (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period (standardDirection i) e he x)) w, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [scalarCommutator, word_derivative_comm period w (standardDirection i) e he]
  rfl

/-- Sum of the actual H⁶ norms of all external transport commutators at one order. -/
def transportCommutatorNorm (n : ℕ) (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period 6 (transportCommutator period w b e)

/-- The actual external transport commutator obeys the radius-loss bound with no cutoff-dependent constant or cutoff-plus-one velocity. -/
theorem transportCommutator_weighted_bound N ρ (hρ : 0 < ρ)
    b e
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u e) 2 (liftMeasure period)) :
    (∑ n ∈ range (N+1), weight ρ n * transportCommutatorNorm period n b e) ≤
      productConstant period 3 * ρ⁻¹ *
        (∑ l ∈ range (N+1), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ range (N+1), (j : ℝ)*weight ρ j * wordSobolevNorm period 6 j e) := by
  calc
    _ ≤ ∑ n ∈ range (N+1), weight ρ n * (productConstant period 3 * commutatorConvolution
        (wordSobolevNorm period 6 · b) (fun l => wordSobolevNorm period 6 (l+1) e) n) :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
        ((fun n
      b e
      (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
      (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
      (hbL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u b) 2 (liftMeasure period))
      (heL : ∀ j, ∀ u : Fin j → Fin 4, MemLp (iteratedFieldDerivative period u e) 2 (liftMeasure period)) ↦ show transportCommutatorNorm period n b e ≤ productConstant period 3 *
        commutatorConvolution (wordSobolevNorm period 6 · b)
          (fun l => wordSobolevNorm period 6 (l+1) e) n by
            have hbi (i : Fin 4) := postcomp_smooth period (coordinate 4 i) b hb
            have hC (i : Fin 4) : ∀ j, ∀ w,
                MemLp (iteratedFieldDerivative period w (coordinate 4 i ∘ b)) 2 (liftMeasure period) :=
              fun j w => postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v => hbL r v) w
            have hD := sum_le_sum (fun w (_ : w ∈ (univ : Finset (Fin n → Fin 4))) => (fun w ↦ show liftSobolevNorm period 6 (transportCommutator period w b e) ≤
                ∑ i, liftSobolevNorm period 6
                  (scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e)) by
                rw [transportCommutator_eq_sum period w b e hb he]
                simpa [wordSobolevNorm_zero] using (wordSobolevNorm_sum_le period univ 6 0
                    (fun i => scalarCommutator period w (coordinate 4 i ∘ b) (fieldDerivative period (standardDirection i) e))
                    (fun i _ => scalarCommutator_smooth period w _ _ (hbi i) (fieldDerivative_smooth period _ e he))
                    (fun i _ => scalarCommutator_all_memLp period w _ _ (hbi i) (fieldDerivative_smooth period _ e he)
                      (hC i) (derivative_all_memLp period e heL i)))) w)
            rw [sum_comm] at hD
            apply hD.trans
            calc
              _ ≤ ∑ i, productConstant period 3 * commutatorConvolution
                  (wordSobolevNorm period 6 · b)
                  (wordSobolevNorm period 6 · (fieldDerivative period (standardDirection i) e)) n := by
                apply sum_le_sum
                intro i _
                apply (commutatorH6Norm_bound period n _ _ (hbi i) (fieldDerivative_smooth period _ e he)
                    (hC i) (derivative_all_memLp period e heL i)).trans
                apply mul_le_mul_of_nonneg_left _ (productConstant_nonneg period 3)
                exact (fun n (A A' B : ℕ → ℝ)
                (hA : ∀ l, A l ≤ A' l) (hB : ∀ l, 0 ≤ B l) ↦ show commutatorConvolution A B n ≤ commutatorConvolution A' B n by
                    rw [commutatorConvolution_eq_sum, commutatorConvolution_eq_sum]
                    exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hA (l+1)) (Nat.cast_nonneg _)) (hB _)) n _ _ _
                  (wordSobolevNorm_postcomp_le period 6 · (coordinate 4 i) (coordinate_norm_le 4 i) b hb hbL)
                  (wordSobolevNorm_nonneg period 6 · _)
              _ = _ := by
                rw [← mul_sum, sum_commutatorConvolution_right]
                simp_rw [← wordSobolevNorm_succ]) n b e hb he hbL heL) (weight_pos hρ n).le
    _ = productConstant period 3 * (∑ n ∈ range (N+1), ∑ l ∈ range n,
        weight ρ n * (n.choose (l+1) : ℝ) * wordSobolevNorm period 6 (l+1) b * wordSobolevNorm period 6 (n-l) e) := by
      simp [commutatorConvolution_eq_sum, mul_sum]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro l hl
      rw [(show n-(l+1)+1 = n-l by have := mem_range.1 hl; omega)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (EulerWeightedConvolution.external_commutator_sum ρ hρ N
        (wordSobolevNorm period 6 · b) (wordSobolevNorm period 6 · e)
        (wordSobolevNorm_nonneg period 6 · b) (wordSobolevNorm_nonneg period 6 · e))
      (productConstant_nonneg period 3)).trans_eq (by ring)

end EulerExternalTransportCommutator
