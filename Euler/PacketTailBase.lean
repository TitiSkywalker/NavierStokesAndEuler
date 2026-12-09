module

public import Euler.PacketCoarseMajorant
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! A single polynomial base absorbs the finite residual multiplicity and
the fixed profile envelope, before the geometric tail is summed. -/

namespace EulerPacketCoarseMajorant


def tailBase (R H C : ℝ) (N : ℕ) : ℝ :=
  (1+C*(1+18*((N+2 : ℕ) : ℝ)^2))*H^2*gradeBase R N

theorem tailBase_nonneg R H C (hC : 0 ≤ C) N :
    0 ≤ tailBase R H C N := by
  unfold tailBase
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg H)) (gradeBase_nonneg R N)

/-- The envelope is absorbed once into the base, with no dependence on
the surviving grade in that base. -/
theorem tailBase_absorption R H C (hC : 0 ≤ C) N n :
    (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2)*(gradeBase R N)^(n+1) ≤
      (tailBase R H C N)^(n+1) := by
  let A : ℝ := 1+C*(1+18*((N+2 : ℕ) : ℝ)^2)
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith only [(show 0 ≤ C*(1+18*((N+2 : ℕ) : ℝ)^2) by positivity)]
  have hH : H^(2*n+2) = (H^2)^(n+1) := by grind [← pow_mul]
  calc
    _ = ((1+18*((N+2 : ℕ) : ℝ)^2)*C)*
        ((H^2)^(n+1)*(gradeBase R N)^(n+1)) := by rw [hH]; ring
    _ ≤ A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) :=
      mul_le_mul_of_nonneg_right (by
          calc
            _ ≤ A := by dsimp [A]; linarith
            _ ≤ A*A^n := le_mul_of_one_le_right (le_trans zero_le_one hA) (one_le_pow₀ hA)
            _ = A^(n+1) := (pow_succ' A n).symm)
        (mul_nonneg (pow_nonneg (sq_nonneg H) _) (pow_nonneg (gradeBase_nonneg R N) _))
    _ = (tailBase R H C N)^(n+1) := by
      unfold tailBase
      rw [mul_pow, mul_pow]
      change A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) =
        (A^(n+1)*(H^2)^(n+1))*(gradeBase R N)^(n+1)
      ring

def tailPolynomialConstant (R H C : ℝ) : ℝ :=
  (1+163*C)*H^2*(4*R*550^2)^110

theorem tailPolynomialConstant_nonneg R H C (hC : 0 ≤ C) :
    0 ≤ tailPolynomialConstant R H C := by
  unfold tailPolynomialConstant
  positivity

/-- Finite multiplicity raises the degree of the base from 220 to 222. -/
theorem tailBase_polynomial_bound R H C (hC : 0 ≤ C) N (hN : 1 ≤ N) :
    tailBase R H C N ≤ tailPolynomialConstant R H C*(N : ℝ)^222 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ hn
  have hA : (N : ℝ)+2 ≤ 3*(N : ℝ) := by linarith
  calc
    _ ≤ ((1+163*C)*(N : ℝ)^2)*H^2*gradeBase R N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (1 : ℝ)+C*(1+18*((N+2 : ℕ) : ℝ)^2) ≤
      (1+163*C)*(N : ℝ)^2 by linarith only [(mul_le_mul_of_nonneg_left (show (1 : ℝ)+18*((N+2 : ℕ) : ℝ)^2 ≤ 163*(N : ℝ)^2 by
          push_cast
          linarith only [(pow_le_pow_left₀ (show (0 : ℝ) ≤ (N : ℝ)+2 by positivity) hA 2), hn2]) hC), hn2]) (sq_nonneg H))
        (gradeBase_nonneg R N)
    _ = tailPolynomialConstant R H C*(N : ℝ)^222 := by
      rw [(fun R N ↦ show gradeBase R N = (4*R*550^2)^110*(N : ℝ)^220 by
          unfold gradeBase
          rw [show 4*R*(550*(N : ℝ))^2 = (4*R*550^2)*(N : ℝ)^2 by ring, mul_pow, ← pow_mul])]
      unfold tailPolynomialConstant
      rw [show 222 = 2+220 from rfl, pow_add]
      ring

end EulerPacketCoarseMajorant
