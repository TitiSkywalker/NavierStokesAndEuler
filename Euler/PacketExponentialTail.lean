module

import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The source's exponential tail follows quantitatively from its polynomial grade base. -/

noncomputable section

namespace EulerPacketTailBound

open Real

theorem grade_ratio_le_decay (k B : ℝ) (hk : 0 < k) (hB : B ≤ k^(1/100 : ℝ)) :
    B/k ≤ k^(-99/100 : ℝ) := by
  calc
    B/k ≤ k^(1/100 : ℝ)/k := div_le_div_of_nonneg_right hB hk.le
    _ = k^(-99/100 : ℝ) := by
      rw [← rpow_sub_one hk.ne']
      norm_num

theorem grade_ratio_le_half (k B : ℝ) (hk : 4 ≤ k) (hB : B ≤ k^(1/100 : ℝ)) :
    B/k ≤ 1/2 := by
  have hk0 : 0 < k := by linarith
  calc
    B/k ≤ k^(-99/100 : ℝ) := grade_ratio_le_decay k B hk0 hB
    _ ≤ k^(-(1/2) : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (sqrt k)⁻¹ := by rw [rpow_neg hk0.le, ← sqrt_eq_rpow]
    _ ≤ 1/2 := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<2) (show (2 : ℝ) ≤ sqrt k by
          have h := sqrt_le_sqrt hk
          norm_num at h
          exact h)

theorem normalized_tail_exponential k B C X (hk : 4 ≤ k) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C) (hB : B ≤ k^(1/100 : ℝ)) (hC : C ≤ k^(1/100 : ℝ))
    (N : ℕ) (hX : 6 ≤ X) (hN : X-1 ≤ (N : ℝ)) :
    2*C*k*B*(B/k)^(N+1) ≤ exp (-(7/10)*X*log k) := by
  have hk0 : 0 < k := by linarith
  calc
    2*C*k*B*(B/k)^(N+1) = (2*(C*k*B))*(B/k)^(N+1) := by ring
    _ ≤ (k^(1/2 : ℝ)*k^(102/100 : ℝ))*(k^(-99/100 : ℝ))^(N+1) :=
      mul_le_mul (mul_le_mul (show (2 : ℝ) ≤ k^(1/2 : ℝ) by
          rw [← sqrt_eq_rpow]
          have h := sqrt_le_sqrt hk
          norm_num at h
          exact h) (show C*k*B ≤ k^(102/100 : ℝ) by
          calc
            C*k*B ≤ k^(1/100 : ℝ)*k*k^(1/100 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC hk0.le) hB hB0 (by positivity)
            _ = k^(1/100 : ℝ)*k^(1 : ℝ)*k^(1/100 : ℝ) := by rw [rpow_one]
            _ = k^(102/100 : ℝ) := by
              rw [← rpow_add hk0, ← rpow_add hk0]
              norm_num) (by positivity) (by positivity)) (pow_le_pow_left₀ (div_nonneg hB0 hk0.le)
          (grade_ratio_le_decay k B hk0 hB) (N+1))
        (by positivity) (by positivity)
    _ = k^((53/100)-(99/100)*(N : ℝ)) := by
      rw [← rpow_mul_natCast hk0.le, ← rpow_add hk0, ← rpow_add hk0]
      congr 1
      push_cast
      ring
    _ ≤ k^(-(7/10)*X) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = exp (-(7/10)*X*log k) := by
      rw [rpow_def_of_pos hk0]
      congr 1
      ring

end EulerPacketTailBound
