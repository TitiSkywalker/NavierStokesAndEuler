module

public import Euler.GevreyMetricEstimate
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.MinMax
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.Prelude
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
open Finset

@[expose] public section

/-! Actual complete-Sobolev control from a positive-radius finite Gevrey bound, for parabolic continuation. -/

noncomputable section

namespace EulerGevreyContinuationNorm

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerJetProductBounds EulerH6Pressure EulerSobolevGevreyOperators EulerPacketWeights EulerGevreyMetricEstimate

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- At every retained derivative order, the Gevrey weight is bounded below by one positive fixed-cutoff weight. -/
theorem weight_lower ρ δ (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1)
    n N (hn : n ≤ N) : weight δ N ≤ weight ρ n := by
  have hf : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hn
  exact div_le_div₀ (pow_nonneg (hδ.le.trans hδρ : 0 ≤ ρ) n) ((pow_le_pow_of_le_one hδ.le hδ1 hn).trans (pow_le_pow_left₀ hδ.le hδρ n) : δ^N ≤ ρ^n) (by positivity) (show (n.factorial : ℝ)^2 ≤ (N.factorial : ℝ)^2 by nlinarith [show (0 : ℝ) ≤ (n.factorial : ℝ) from Nat.cast_nonneg _])

variable (period : ℝ) [Fact (0 < period)]

/-- A metric Gevrey bound gives the actual finite-Sobolev state bound needed by the uniform local restart theorem. -/
theorem norm_le_metric {s} N hN (hS : s ≤ N+6) ρ δ
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1)
    K (u : SobolevSpace period s) c (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ inner ℝ (K v) v) :
    ‖u‖ ≤ metricAmplification c*energyNorm period N hN ρ K u / weight δ N := by
  exact ((fun {s : ℕ} N (hS : s ≤ N+6) (ρ δ : ℝ)
      (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hδ1 : δ ≤ 1) (u : SobolevSpace period s) ↦ show ‖u‖ ≤ weightedNorm period 6 N ρ u / weight δ N by
      have hρ : 0 < ρ := hδ.trans_le hδρ
      have hw : 0 < weight δ N := weight_pos hδ N
      change ‖u.val‖ ≤ _
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (weightedNorm_nonneg period 6 N ρ hρ u) hw.le)).2
      intro w
      have hm : w.1.val ≤ N+6 := (Nat.le_of_lt_succ w.1.isLt).trans hS
      let n := min w.1.val N
      exact (le_div_iff₀ hw).2 (by simpa [mul_comm] using (show weight δ N*‖u.val w‖ ≤ weightedNorm period 6 N ρ u by
          calc
            _ ≤ weight ρ n*‖u.val w‖ := mul_le_mul_of_nonneg_right (weight_lower ρ δ hδ hδρ hδ1 n N (Nat.min_le_right w.1.val N : n ≤ N)) (norm_nonneg _)
            _ ≤ weight ρ n*blockNorm period (toJet period u) 6 n := mul_le_mul_of_nonneg_left (((fun {s : ℕ} u (w : SobolevWord s) ↦ show ‖u.val w‖ ≤ levelNorm period (toJet period u) w.1.val by
                rw [levelNorm_eq_words]
                have h := single_le_sum (s := (univ : Finset (Fin w.1.val → Fin 4)))
                  (fun v _ => norm_nonneg ((toJet period u).word v)) (mem_univ w.2)
                rw [toJet_word period u (by have := w.1.isLt; omega) w.2] at h
                exact h) u w).trans ((fun {s : ℕ} (u : SobolevSpace period s) (N m : ℕ) (hm : m ≤ N+6) ↦ show levelNorm period (toJet period u) m ≤ blockNorm period (toJet period u) 6 (min m N) by
                let n := min m N
                have hr : m-n ≤ 6 := by dsimp [n]; omega
                have h := single_le_sum (s := range 7)
                  (fun r _ => (levelNorm_nonneg (toJet period u) : 0 ≤ levelNorm period (toJet period u) (n+r)))
                  (show m-n ∈ range 7 by exact mem_range.2 (by omega))
                rw [(Nat.add_sub_of_le (Nat.min_le_left m N : n ≤ m) : n+(m-n) = m)] at h
                exact h) u N w.1.val hm)) (weight_pos hρ n).le
            _ ≤ _ := (single_le_sum (s := range (N+1))
                (fun i _ => mul_nonneg (weight_pos hρ i).le (show 0 ≤ blockNorm period (toJet period u) 6 i from blockNorm_nonneg _))
                (show n ∈ range (N+1) by exact mem_range.2 (by omega)))))) N hS ρ δ hδ hδρ hδ1 u).trans
    (div_le_div_of_nonneg_right (weightedNorm_le_energy period N hN ρ (hδ.trans_le hδρ) K u c hc hK) (weight_pos hδ N).le)

end EulerGevreyContinuationNorm
