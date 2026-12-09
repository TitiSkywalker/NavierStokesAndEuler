module

public import Euler.PacketMajorantShift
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
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! A polynomial base controls every surviving finite packet grade after the final factorial split. -/

namespace EulerPacketCoarseMajorant

open EulerGevrey


/-- Its N-degree is 220, leaving room in the source's exponent 300 for finite sums. -/
def gradeBase (R : ℝ) (N : ℕ) : ℝ := (4*R*(550*(N : ℝ))^2)^110

theorem gradeBase_nonneg R N : 0 ≤ gradeBase R N := by
  unfold gradeBase
  positivity

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The external derivative radius is enlarged once; all grade dependence is in one polynomial base. -/
theorem majorant_grade_bound R (hR : 1 ≤ R) N p d n
    (hN : 1 ≤ N) (hp : p ≤ 2*N+2) (hd : d ≤ 110*(p+1)) :
    majorant R d n ≤ (gradeBase R N)^(p+1)*majorant (4*R) 0 n := by
  have hB : (1 : ℝ) ≤ 550*(N : ℝ) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact (majorant_coarse_split R (by linarith) d n).trans
    (mul_le_mul_of_nonneg_right (show (4*R)^d*(d.factorial : ℝ)^2 ≤ (gradeBase R N)^(p+1) by
        calc
          _ ≤ (4*R)^d*((550*(N : ℝ))^d)^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity) ((show (d.factorial : ℝ) ≤ (550*(N : ℝ))^d by
                exact_mod_cast ((Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (show d ≤ 550*N by omega) d)))) 2) (pow_nonneg (by linarith) _)
          _ = (4*R*(550*(N : ℝ))^2)^d := by
            rw [(show ((550*(N : ℝ))^d)^2=((550*(N : ℝ))^2)^d by rw [← pow_mul, ← pow_mul, Nat.mul_comm d 2])]
            exact (mul_pow (4*R) ((550*(N : ℝ))^2) d).symm
          _ ≤ (4*R*(550*(N : ℝ))^2)^(110*(p+1)) := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4*R*(550*(N : ℝ))^2 by nlinarith) hd
          _ = (gradeBase R N)^(p+1) := by rw [pow_mul]; rfl) (majorant_nonneg (4*R) (by linarith) 0 n))

end EulerPacketCoarseMajorant
