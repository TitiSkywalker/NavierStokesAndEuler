module

public import Euler.GevreyCorrectionSplit
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Init.TacticsExtra
open Finset

@[expose] public section

/-! The actual base-order pressure commutator needs only one fewer pressure derivative. -/

noncomputable section

namespace EulerBasePressureCommutator

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerH6Pressure EulerJetProductBounds EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Sum of the strictly positive coefficient derivative bounds at the fixed base index six. -/
def baseCoefficientSum {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection 6 A) : ℝ :=
  ∑ l ∈ range 6, boundLevel period K (l+1)

omit [Fact (0 < period)] in
theorem baseCoefficientSum_nonneg {A}
    (K : CoefficientJet period standardDirection 6 A) : 0 ≤ baseCoefficientSum period K :=
  sum_nonneg fun _ _ => boundLevel_nonneg K

/-- Summing all base orders through six leaves a fixed constant and only H⁵ pressure. -/
theorem base_sum_bound {A} {p}
    (K : CoefficientJet period standardDirection 6 A)
    (J : SpatialJet period standardDirection 6 p) :
    (∑ r ∈ range 7, commutatorBlock K J 0 r) ≤
      448 * baseCoefficientSum period K * sobolevSize period (directions := standardDirection) 5 p := by
  exact (sum_le_sum (s := range 7) (fun r hr => (fun {A : SmoothCoefficient period} {p : LiftL2 period}
      (K : CoefficientJet period standardDirection 6 A)
      (J : SpatialJet period standardDirection 6 p) r hr ↦ show commutatorBlock K J 0 r ≤ 64 * baseCoefficientSum period K * sobolevSize period (directions := standardDirection) 5 p by
      apply (commutatorBlock_bound K J (by omega : r+0 ≤ 6)).trans
      rw [commutatorConvolution_eq_sum]

      apply (show (∑ l ∈ range r, (r.choose (l+1) : ℝ)*coefficientBlock period K 0 (l+1)*blockNorm period J 0 (r-(l+1))) ≤
          64 * (∑ l ∈ range r, boundLevel period K (l+1)) * sobolevSize period (directions := standardDirection) 5 p by
          rw [mul_sum, sum_mul]
          apply sum_le_sum
          intro l hl
          have hj : r-(l+1) ≤ 5 := by have := mem_range.1 hl; omega
          simpa [coefficientBlock, blockNorm] using
            (mul_le_mul (mul_le_mul_of_nonneg_right (show (r.choose (l+1) : ℝ) ≤ 64 by
                exact (show (r.choose (l+1) : ℝ) ≤ (2 : ℝ)^r by exact_mod_cast Nat.choose_le_two_pow r (l+1)).trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr).trans_eq (by norm_num))) (boundLevel_nonneg K))
              ((fun {p : LiftL2 period}
            (J : SpatialJet period standardDirection 6 p) {j : ℕ} (hj : j ≤ 5) ↦ show levelNorm period J j ≤ sobolevSize period (directions := standardDirection) 5 p by
                  rw [← blockNorm_zero_eq_size J (by norm_num : 5 ≤ 6)]
                  change levelNorm period J j ≤ ∑ r ∈ range 6, levelNorm period J r
                  exact single_le_sum (fun r _ => (levelNorm_nonneg J : 0 ≤ levelNorm period J r)) (mem_range.2 (by omega) : j ∈ range 6)) J hj) (levelNorm_nonneg J)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (boundLevel_nonneg K)))).trans
      apply mul_le_mul_of_nonneg_right _ (sobolevSize_nonneg 5 p)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
      exact sum_le_sum_of_subset_of_nonneg (range_mono hr) (fun _ _ _ => boundLevel_nonneg K)) K J r (by have := mem_range.1 hr; omega))).trans_eq (by simp [sum_const, card_range, nsmul_eq_mul]; ring)

/-- The actual base pressure commutators after an external derivative word. -/
def basePressureBlock {s : ℕ} {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : CoefficientJet period standardDirection 6 A)
    (J : SpatialJet period standardDirection s p) (n : ℕ) (hn : n+6 ≤ s) : ℝ :=
  ∑ w, ∑ r ∈ range 7,
    commutatorBlock K (SpatialJet.derivativeJet (q := 6) J w hn) 0 r

/-- At every external order, the base commutator loses no external derivative. -/
theorem basePressureBlock_bound {s} {A} {p}
    (K : CoefficientJet period standardDirection 6 A)
    (J : SpatialJet period standardDirection s p) n hn :
    basePressureBlock period K J n hn ≤ 448 * baseCoefficientSum period K * blockNorm period J 5 n := by
  rw [blockNorm_eq_word_sizes J (by omega : n+5 ≤ s), mul_sum]
  exact sum_le_sum fun w _ => base_sum_bound period K (SpatialJet.derivativeJet J w hn)

/-- The complete finite weighted base pressure commutator is controlled by the unshifted H⁵ pressure sum. -/
theorem basePressure_weighted_bound {s} {A} {p}
    (K : CoefficientJet period standardDirection 6 A)
    (J : SpatialJet period standardDirection s p) N (hN : N+6 ≤ s)
    ρ (hρ : 0 < ρ) :
    (∑ n : Fin (N+1), weight ρ n.val * basePressureBlock period K J n.val (by have := n.isLt; omega)) ≤
      448 * baseCoefficientSum period K * ∑ n ∈ range (N+1), weight ρ n * blockNorm period J 5 n := by
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  exact sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_left (basePressureBlock_bound period K J n.val (by have := n.isLt; omega))
      (weight_pos hρ n.val).le).trans_eq (by ring)

end EulerBasePressureCommutator
