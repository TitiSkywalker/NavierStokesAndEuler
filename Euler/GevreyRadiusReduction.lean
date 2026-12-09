module

public import Euler.GevreyRestriction
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Coe
public import Init.Conv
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra

@[expose] public section

/-! Radius reduction for actual finite weighted Sobolev norms. -/

noncomputable section

namespace EulerGevreyRadiusReduction

open Finset EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
theorem weight_mono_radius {r R} (hr : 0 ≤ r) (hR : r ≤ R) n :
    weight r n ≤ weight R n := div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hR n) (sq_nonneg _)

theorem weightedNorm_mono_radius {s} q N {r R}
    (hr : 0 ≤ r) (hR : r ≤ R) (u : SobolevSpace period s) :
    weightedNorm period q N r u ≤ weightedNorm period q N R u := sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (weight_mono_radius hr hR n) (blockNorm_nonneg _)

omit [Fact (0 < period)] in
theorem weightedCoefficient_mono_radius {s} {A}
    (K : CoefficientJet period standardDirection s A) q N {r R}
    (hr : 0 ≤ r) (hR : r ≤ R) :
    weightedCoefficient period K q N r ≤ weightedCoefficient period K q N R := sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
    (weight_mono_radius hr hR n) (coefficientBlock_nonneg _)

theorem weightedNorm_mono_cutoff {s} q {N M} (hNM : N ≤ M)
    r (hr : 0 < r) (u : SobolevSpace period s) :
    weightedNorm period q N r u ≤ weightedNorm period q M r u := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun n _ _ => mul_nonneg (weight_pos hr n).le (blockNorm_nonneg _))

omit [Fact (0 < period)] in
theorem weightedCoefficient_mono_cutoff {s} {A}
    (K : CoefficientJet period standardDirection s A) q {N M} (hNM : N ≤ M)
    r (hr : 0 < r) :
    weightedCoefficient period K q N r ≤ weightedCoefficient period K q M r := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun n _ _ => mul_nonneg (weight_pos hr n).le (coefficientBlock_nonneg _))

/-- A retained weighted norm depends only on the genuine underlying field. -/
theorem weightedNorm_unique {s t} q N r
    (u : SobolevSpace period s) (v : SobolevSpace period t)
    (huv : value period u = value period v) (hs : N+q ≤ s) (ht : N+q ≤ t) :
    weightedNorm period q N r u = weightedNorm period q N r v := by
  apply sum_congr rfl
  intro n hn
  congr 1
  exact blockNorm_unique period (toJet period u) (toJet period v) huv
    (by have := mem_range.1 hn; omega) (by have := mem_range.1 hn; omega)

/-- Halving the positive radius pays for one full spatial/angular derivative,
with no dependence on the external cutoff. -/
theorem weightedNorm_derivative_half {s} q N (hN : N+q ≤ s)
    R (hR : 0 < R) u :
    (∑ i, weightedNorm period q N (R/2) (derivativeOperator period s i u)) ≤
      (4/R)*weightedNorm period q (N+1) R u := by
  calc
    _ = ∑ n ∈ range (N+1), weight (R/2) n * blockNorm period (toJet period u) q (n+1) := by
      unfold weightedNorm
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [← mul_sum, (fun {s : ℕ} (q n : ℕ) hn
      u ↦ show (∑ i, blockNorm period (toJet period (derivativeOperator period s i u)) q n) =
        blockNorm period (toJet period u) q (n+1) by
          let J : SpatialJet period standardDirection (s+1) (value period u) :=
            .succ (fun i => value period (derivativeOperator period s i u))
              (fun i => toJet period (derivativeOperator period s i u))
              (derivativeOperator_hasDerivAt period · u)
          rw [blockNorm_unique period (toJet period u) J rfl (by omega) (by omega), blockNorm_succ]
          rfl) q n (by have := mem_range.1 hn; omega)]
    _ ≤ ∑ n ∈ range (N+1), (4/R)*weight R (n+1)*blockNorm period (toJet period u) q (n+1) := sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
        ((fun R hR n ↦ show weight (R/2) n ≤ (4/R)*weight R (n+1) by
            unfold weight
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ R, div_pow]
            rw [(show (4/R)*(R^n*R/(((n+1 : ℕ) : ℝ)*(n.factorial : ℝ))^2) =
                4*R^n/(((n+1 : ℕ) : ℝ)^2*(n.factorial : ℝ)^2) by field_simp), div_div]
            apply (div_le_div_iff₀ (mul_pos (show (0 : ℝ) < (2 : ℝ)^n by positivity) (sq_pos_of_pos (show (0 : ℝ) < (n.factorial : ℝ) by positivity))) (by positivity)).2
            linarith only [(mul_le_mul_of_nonneg_left ((show ((n+1 : ℕ) : ℝ)^2 ≤ 4*(2 : ℝ)^n by
                induction n with
                | zero => norm_num
                | succ n ih =>
                  by_cases h0 : n = 0
                  · subst n; norm_num
                  by_cases h1 : n = 1
                  · subst n; norm_num
                  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
                  calc
                    _ ≤ 2*((n+1 : ℕ) : ℝ)^2 := (show ((n+1+1 : ℕ) : ℝ)^2 ≤ 2*((n+1 : ℕ) : ℝ)^2 by
                        push_cast
                        linarith [sq_nonneg ((n : ℝ)-2)])
                    _ ≤ 2*(4*(2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
                    _ = _ := by rw [pow_succ]; ring)) (mul_nonneg (pow_nonneg hR.le n) (sq_nonneg (n.factorial : ℝ))))]) R hR n) (blockNorm_nonneg _)
    _ = (4/R)*(∑ n ∈ range (N+1), weight R (n+1)*blockNorm period (toJet period u) q (n+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold weightedNorm
      conv_rhs => rw [sum_range_succ']
      exact le_add_of_nonneg_right
        (mul_nonneg (weight_pos hR 0).le (blockNorm_nonneg (q := q) (n := 0) (toJet period u)))

end EulerGevreyRadiusReduction
