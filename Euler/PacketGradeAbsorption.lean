module

public import Euler.PacketShiftArithmetic
public import Euler.PacketCylinderFieldBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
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

/-! One spare factorial shift pays all finite grade sums without changing the external radius. -/

namespace EulerGevrey

theorem finite_cost_absorbed C R (hC : 0 ≤ C) (hCR : C ≤ R)
    (m d n : ℕ) (hd : 0 < d) (hm : m ≤ d^2) :
    (C*(m : ℝ))*majorant R (d-1) n ≤ majorant R d n := by
  have he := majorant_succ_identity R (d-1) n
  rw [show d-1+1=d by omega,show n+(d-1)+1=n+d by omega] at he
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ ((n+d : ℕ) : ℝ)^2 by exact_mod_cast hm.trans (Nat.pow_le_pow_left (by omega : d ≤ n+d) 2 : d^2 ≤ (n+d)^2)) hC).trans (mul_le_mul_of_nonneg_right hCR (sq_nonneg _)) : C*(m : ℝ) ≤ R*((n+d : ℕ) : ℝ)^2) (majorant_nonneg R (hC.trans hCR : 0 ≤ R) (d-1) n)).trans_eq he.symm

end EulerGevrey

namespace EulerPacketCylinderField.Field

open Set Finset EulerGevrey EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

theorem wordBound_finset_absorb {ι} s f
    (G : ∀ i, Field P T (f i)) q R C d (shift : ι → ℕ)
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCR : C ≤ R) (hd : 0 < d)
    (hcount : s.card ≤ d^2) (hshift : ∀ i ∈ s, shift i < d)
    (hG : ∀ i ∈ s, (G i).WordBound q R C (shift i)) :
    (finsetSum s f G).WordBound q R 1 d := by
  intro n
  have hn := (wordBound_finsetSum s f G (fun _ => C)
      (fun i hi => (hG i hi).mono_shift hR hC (by have := hshift i hi; omega : shift i ≤ d-1))) n
  simp [sum_const,nsmul_eq_mul] at hn
  rw [mul_comm (s.card : ℝ) C] at hn
  simpa [one_mul] using hn.trans (finite_cost_absorbed C R hC hCR s.card d n hd hcount)

end EulerPacketCylinderField.Field

namespace EulerPacketShiftArithmetic

/-- Even a padded quadratic family of grade terms is paid by the source's spare shift. -/
theorem padded_grade_count p (hp : 2 ≤ p) :
    100*(p+2)^2 ≤ (meanForceShift p)^2 ∧ 100*(p+2)^2 ≤ (highForceShift p)^2 := by
  obtain ⟨hm,hh⟩ := force_shift_dominates_grade p hp
  have hA : 100*(p+2)^2 ≤ (25*p)^2 := by
    nlinarith
  exact ⟨hA.trans (Nat.pow_le_pow_left hm 2),hA.trans (Nat.pow_le_pow_left hh 2)⟩

end EulerPacketShiftArithmetic
