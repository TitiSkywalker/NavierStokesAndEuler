module

public import Euler.PacketTailBase
public import Euler.PacketFiniteProfileBounds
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
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! Low packet grades retain fixed polynomial costs; higher grades use one common tail base. -/

noncomputable section

namespace EulerPacketCylinderField

open EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerPacketCoarseMajorant EulerGevrey

def fixedVelocityGradeCost (R H : ℝ) (n : ℕ) : ℝ :=
  (3*H^(2*n))*((4*R)^(highShift n)*((highShift n).factorial : ℝ)^2)

theorem fixedVelocityGradeCost_nonneg R H (hR : 0 ≤ R) n :
    0 ≤ fixedVelocityGradeCost R H n := by
  unfold fixedVelocityGradeCost
  rw [pow_mul H 2 n]
  positivity

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d n : ℕ} {R A H : ℝ}

theorem WordBound.split_fixed_shift (hG : G.WordBound q R A d) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    G.WordBound q (4*R) (A*((4*R)^d*(d.factorial : ℝ)^2)) 0 := by
  intro j
  exact (hG j).trans ((mul_le_mul_of_nonneg_left (majorant_coarse_split R hR d j) hA).trans_eq
    (by ring))

theorem WordBound.fixed_velocity_grade (hG : G.WordBound q R (3*H^(2*n)) (highShift n))
    (hR : 0 ≤ R) (hH : 0 ≤ H) :
    G.WordBound q (4*R) (fixedVelocityGradeCost R H n) 0 :=
  hG.split_fixed_shift hR (mul_nonneg (by norm_num) (pow_nonneg hH _))

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem WordBound.coarse_velocity_grade (hG : G.WordBound q R (3*H^(2*n)) (highShift n))
    (hR : 1 ≤ R) (hH : 1 ≤ H) C (hC : 1 ≤ C) N (hN : 1 ≤ N)
    (hn : n ≤ 2*N+2) : G.WordBound q (4*R) ((tailBase R H C N)^(n+1)) 0 := by
  have hNN : (2 : ℝ) ≤ ((N+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N+2 by omega)
  exact ((hG.mono_amplitude (zero_le_one.trans hR) (show 3*H^(2*n) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2) by
        calc
          _ ≤ 3*H^(2*n+2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_right ((show (3 : ℝ) ≤ 1+18*((N+2 : ℕ) : ℝ)^2 by nlinarith).trans (le_mul_of_one_le_right (by positivity) hC) : (3 : ℝ) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C) (pow_nonneg (zero_le_one.trans hH : 0 ≤ H) _))).coarse_grade hR (show 0 ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2) by positivity) N n hN hn
      (show highShift n ≤ 110*(n+1) by unfold highShift; omega)).mono_amplitude (by linarith) (tailBase_absorption R H C (zero_le_one.trans hC : 0 ≤ C) N n)

end Field
end EulerPacketCylinderField
