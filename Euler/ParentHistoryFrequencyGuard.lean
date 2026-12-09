module

public import Euler.PacketSourceParameterScales
public import Euler.PacketNestedHorizons
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Init.Tactics
public import Init.TacticsExtra

@[expose] public section

/-! Reciprocal history times fit the literal previous-frequency budget.
Only the first geometric step needs coupling and tilt bounds. All later
step lengths are nonnegative independently of any future frame invariant. -/

noncomputable section

namespace EulerParentHistoryFrequency

open Real EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence
  EulerPacketSourceParameterScales EulerPacketSourceScaleActual
  EulerPacketNestedHorizons EulerPacketBaseGuardScales

theorem frequency_monotone J (hJ : 2 ≤ J) X (hX : 0 ≤ X) :
    Monotone (frequency J X) := by
  apply monotone_nat_of_le_succ
  intro n
  let j : ℝ := (J+n : ℕ)
  have hj2 : (2 : ℝ) ≤ j := by
    dsimp [j]
    exact_mod_cast (show 2 ≤ J+n by omega)
  apply exp_le_exp.2
  change scaleSequence J X n/j^2 ≤ scaleSequence J X (n+1)/((J+(n+1) : ℕ) : ℝ)^2
  rw [scaleSequence_succ,(show ((J+(n+1) : ℕ) : ℝ)=j+1 by
      dsimp [j]
      push_cast
      ring)]
  apply (div_le_div_iff₀ (sq_pos_of_pos (show 0 < j by linarith only [hj2])) (sq_pos_of_pos (by positivity))).2
  calc
    scaleSequence J X n*(j+1)^2 ≤ scaleSequence J X n*(j^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show j+1 ≤ j^2 by linarith only [hj2,sq_nonneg (j-2)]) 2 : (j+1)^2 ≤ (j^2)^2) (hX.trans (sequence_initial_le J (by omega) X hX n) : 0 ≤ scaleSequence J X n)
    _ = (j^2*scaleSequence J X n)*j^2 := by ring

theorem initial_frequency_le_previous J D (hJ : 3 ≤ J) X (hX : 0 ≤ X)
    (hbase : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4)) n :
    X^D ≤ previousFrequency J D X n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact ((show X^D ≤ frequency J X 0 by
        let j : ℝ := (J-1 : ℕ)
        apply hbase.trans
        change exp (X/j^4) ≤ exp (X/(J : ℝ)^2)
        exact exp_le_exp.2 (div_le_div_of_nonneg_left hX (sq_pos_of_pos (show (0 : ℝ) < J by exact_mod_cast (show 0 < J by omega))) (show (J : ℝ)^2 ≤ j^4 by
            rw [(show (J : ℝ)=j+1 by
                dsimp [j]
                exact_mod_cast (show J=J-1+1 by omega))]
            simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) (show j+1 ≤ j^2 by
                linarith only [(show (2 : ℝ) ≤ j by
                dsimp [j]
                exact_mod_cast (show 2 ≤ J-1 by omega)),sq_nonneg (j-2)]) 2)))).trans
      (frequency_monotone J (by omega) X hX (Nat.zero_le n))

theorem previousFrequency_one_le J D (hJ : 3 ≤ J) X (hX : 1 ≤ X)
    (hbase : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4)) n :
    1 ≤ previousFrequency J D X n := by grind [one_le_pow₀, initial_frequency_le_previous, zero_le_one]

theorem base_inverse_le_previous_frequency_pow80 J D (hJ : 3 ≤ J) (hD : 2000 ≤ D)
    X (hX : 2 ≤ X)
    (hbase : X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4)) n :
    12/baseHorizon J X ≤ previousFrequency J D X n^80 := by
  exact ((show 12/baseHorizon J X ≤ previousFrequency J D X n by
      exact ((fun hJ ↦ show 12/baseHorizon J X ≤ X^D by
          have hx1 : 1 ≤ X := by linarith only [hX]
          calc
            12/baseHorizon J X ≤ 2*X^1000 := base_inverse_time_le J hJ X hx1
            _ ≤ X^1000*X^1000 := mul_le_mul_of_nonneg_right (hX.trans (by
                simpa [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 1000)) : 2 ≤ X^1000) (pow_nonneg (zero_le_one.trans hx1 : 0 ≤ X) 1000)
            _ = X^2000 := by rw [← pow_add]
            _ ≤ X^D := pow_le_pow_right₀ hx1 hD) (by omega)).trans
        (initial_frequency_le_previous J D hJ X (by linarith only [hX]) hbase n))).trans (by
    simpa [pow_one] using pow_le_pow_right₀ (previousFrequency_one_le J D hJ X (by linarith only [hX]) hbase n) (by decide : 1 ≤ 80))

end EulerParentHistoryFrequency
