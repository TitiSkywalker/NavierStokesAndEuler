module

public import Euler.PacketCylinderLinearTermBudget
public import Euler.PacketResidualTailFields
public import Euler.PacketFiniteVelocityBounds
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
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
public import Init.Tactics

@[expose] public section

/-! The only surviving linear tail grade has the same fixed coefficient budget. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketShiftArithmetic EulerParameterWordGevrey

theorem CoefficientBudget.linear_and_pressure_le {P T} [Fact (0 < P)]
    {O} {C : CoefficientData P T O} (B : CoefficientBudget C) :
    B.linearCost+B.multiplierCost ≤ B.termCost := by
  have hs := B.slowCost_nonneg
  unfold linearCost termCost
  linarith

namespace PrefixBound

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T (N+1) a} {hT : 0 ≤ T}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} (B : PrefixBound F hT S R)
  {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)

include B

theorem tail_linear_bound hTime (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R)
    {corrector_t} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hTime.le (F.corrector N (by omega)) Ct)
    pressure
    (hCtB : (Ct.normalized hT (S.high N) (S.high_pos N)).WordBound 6 R 1 (highShift N))
    (hpB : (pressure.normalized hT (S.high N) (S.high_pos N)).WordBound 6 R 1 (highShift N))
    n :
    (F.tailLinearField C hTime Ct hCt pressure n).WordBound 6 R
      (BC.termCost*S.H0^(2*n+2)) (110*(n+1)) := by
  by_cases hn : n=N+1
  · have hC := B.corrector N (by omega) hN
    apply (((((BC.previousLinear_bound hTime S (N+1) (S.high N) (S.high_pos N)
          (F.corrector N (by omega)) Ct hCt
          (by simpa only [Field.WordBound,Field.normalized_path,Nat.add_sub_cancel] using hC)
          (by simpa only [Field.WordBound,Field.normalized_path,Nat.add_sub_cancel] using hCtB) hRc (by simp)).remove_profile hTime.le (S.high N) (S.high_pos N)
        (S.H0^(2*N)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse N hN)).add ((BC.previousPressure_bound hTime S (N+1) (S.high N) (S.high_pos N)
          (a N).highPressure pressure
          (by simpa only [Field.WordBound,Field.normalized_path,Nat.add_sub_cancel] using hpB) hRc (by simp)).remove_profile hTime.le (S.high N) (S.high_pos N)
        (S.H0^(2*N)) (pow_nonneg S.H0_pos.le _) (S.high_le_coarse N hN))).mono_amplitude (zero_le_one.trans hR) (show S.H0^(2*N)*BC.linearCost+S.H0^(2*N)*BC.multiplierCost ≤
          BC.termCost*S.H0^(2*n+2) by
          calc
            _ = (BC.linearCost+BC.multiplierCost)*S.H0^(2*N) := by ring
            _ ≤ BC.termCost*S.H0^(2*N) :=
              mul_le_mul_of_nonneg_right BC.linear_and_pressure_le (pow_nonneg S.H0_pos.le _)
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ S.H0_one_le (by omega)) BC.termCost_nonneg)).mono_shift hR
        (mul_nonneg BC.termCost_nonneg (pow_nonneg S.H0_pos.le _))
        (show highShift (N+1-1) ≤ 110*(n+1) by unfold highShift; omega)).of_raw_eq (F.tailLinearField C hTime Ct hCt pressure n)
    intro t x θ
    simp only [ite_eq_left hn]
    rfl
  · exact (Field.wordBound_of_zero (F.tailLinearField C hTime Ct hCt pressure n)
      (fun _ _ _ => by rw [ite_eq_right hn]) 6 R (110*(n+1))).mono_amplitude
      (zero_le_one.trans hR) (mul_nonneg BC.termCost_nonneg (pow_nonneg S.H0_pos.le _))

end PrefixBound
end EulerPacketCylinderField
