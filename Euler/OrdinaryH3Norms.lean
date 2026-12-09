module

public import Euler.OrdinaryWordBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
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

@[expose] public section

/-! Explicit finite-dimensional norm comparisons for the actual H³ energy. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerSmoothSobolev Finset

def tensorNorm (s : ℕ) (A : SmoothL2Field Space) : ℝ := ∑ n ∈ range (s+1), ‖A.jetLp n‖

theorem tensorNorm_eq s A :
    tensorNorm s A=realTensorSobolevNorm 3 s A.field := by simp [tensorNorm, realTensorSobolevNorm, norm_jetLp]

theorem tensorNorm_nonneg s A : 0 ≤ tensorNorm s A :=
  sum_nonneg (fun _ _ => norm_nonneg _)

theorem wordBound_tensorNorm s A : WordBound s (tensorNorm s A) A := by
  intro n hn w
  exact (wordField_toLp_norm_le A w).trans
    (single_le_sum (fun _ _ => norm_nonneg _) (mem_range.2 (by omega)))

theorem tensorNorm_three_le A M (hA : WordBound 3 M A) :
    tensorNorm 3 A ≤ 40*M := by
  calc
    _ ≤ ∑ n ∈ range 4, (3 : ℝ)^n*M := sum_le_sum
      (fun n hn => wordBound_jet_norm hA (by have := mem_range.1 hn; omega))
    _ = _ := by norm_num [sum_range_succ]; ring

theorem tensorNorm_le_sqrt_energy A :
    tensorNorm 3 A ≤ 40*Real.sqrt (wordEnergy 3 A) :=
  tensorNorm_three_le A _ (wordBound_sqrt_energy 3 A)

theorem energy_le_tensorNorm_sq A :
    wordEnergy 3 A ≤ 40*(tensorNorm 3 A)^2 := by
  calc
    _ ≤ ∑ n ∈ range 4, ∑ _w, (tensorNorm 3 A)^2 := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro w _
      exact pow_le_pow_left₀ (norm_nonneg _) ((wordBound_tensorNorm 3 A) n (by have := mem_range.1 hn; omega) w) 2
    _ = _ := by norm_num [sum_range_succ]; ring

end EulerOrdinarySobolev
