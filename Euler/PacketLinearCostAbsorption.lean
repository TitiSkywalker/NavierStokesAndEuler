module

public import Euler.PacketGradeAbsorption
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
public import Init.Tactics

@[expose] public section

/-! A single spare shift absorbs every fixed linear-operator amplitude at the same radius. -/

namespace EulerGevrey

end EulerGevrey

namespace EulerPacketCylinderField.Field

open EulerGevrey EulerPacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d e : ℕ} {R A : ℝ}

theorem WordBound.absorb_amplitude (hG : G.WordBound q R A d) (hA : 0 ≤ A) (hAR : A ≤ R) :
    G.WordBound q R 1 (d+1) := by
  intro n
  simpa [one_mul] using (hG n).trans ((fun (A R : ℝ) (hA : 0 ≤ A) (hAR : A ≤ R) (d n : ℕ) ↦ show A*majorant R d n ≤ majorant R (d+1) n by
      simpa [Nat.cast_one,mul_one,Nat.add_sub_cancel] using (finite_cost_absorbed A R hA hAR 1 (d+1) n (by omega) (show 1 ≤ (d+1)^2 by simpa using Nat.pow_le_pow_left (by omega : 1 ≤ d+1) 2))) A R hA hAR d n)

theorem WordBound.absorb_amplitude_to (hG : G.WordBound q R A d)
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hAR : A ≤ R) (hde : d+1 ≤ e) : G.WordBound q R 1 e :=
  (hG.absorb_amplitude hA hAR).mono_shift hR zero_le_one hde

end EulerPacketCylinderField.Field
