module

public import Euler.PacketCoarseMajorant
public import Euler.PacketMeanGradeBounds
public import Euler.PacketProfileBudget
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Removing the bounded time profile and performing the one final coarse factorial split. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set EulerPacketProfileRecursion EulerGevrey EulerPacketCoarseMajorant

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

theorem WordBound.remove_profile hT
    g hg
    (hG : (G.normalized hT g hg).WordBound q R A d)
    C (hC : 0 ≤ C) (hbound : ∀ t, g t ≤ C) : G.WordBound q R (C*A) d := by
  simpa [one_mul] using ((hG.changeProfile hT (ContinuousMap.const (Icc (0 : ℝ) T) 1) (fun _ => zero_lt_one)
      C hC (by simpa [ContinuousMap.const_apply,mul_one] using hbound)).of_normalized_const hT 1 zero_lt_one)

theorem WordBound.coarse_grade (hG : G.WordBound q R A d) (hR : 1 ≤ R) (hA : 0 ≤ A)
    N p (hN : 1 ≤ N) (hp : p ≤ 2*N+2) (hd : d ≤ 110*(p+1)) :
    G.WordBound q (4*R) (A*(gradeBase R N)^(p+1)) 0 := by
  intro n
  exact (hG n).trans ((mul_le_mul_of_nonneg_left (majorant_grade_bound R hR N p d n hN hp hd) hA).trans_eq
    (by ring))

end EulerPacketCylinderField.Field

namespace EulerPacketTimeProfile.Scales

variable {K : Type*} [TopologicalSpace K] (S : Scales K)

theorem mean_le_coarse p t : S.mean p t ≤ S.H0^(2*p) :=
  pow_le_pow_right₀ S.H0_one_le (by omega : 2*p-2 ≤ 2*p)

theorem high_le_coarse p (hp : 1 ≤ p) t : S.high p t ≤ S.H0^(2*p) := by
  change S.growth t*S.H0^(2*p-2) ≤ _
  calc
    _ ≤ S.H0*S.H0^(2*p-2) :=
      mul_le_mul_of_nonneg_right (S.growth_le t) (pow_nonneg S.H0_pos.le _)
    _ = S.H0^(2*p-2+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := pow_le_pow_right₀ S.H0_one_le (by omega)

end EulerPacketTimeProfile.Scales

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set Space} {a : Profile}
  {G : ProfileRegularity P T hT support a} {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}
  (B : ProfileBudget G S R p)

include B

theorem high_unnormalized (hp : 1 ≤ p) : G.high.WordBound 6 R (S.H0^(2*p)) (highShift p) := by grind [mul_one, B.high.remove_profile, S.high_pos, pow_nonneg, S.H0_pos, S.high_le_coarse]

theorem highDerivative_unnormalized (hp : 1 ≤ p) :
    G.highDerivative.WordBound 6 R (S.H0^(2*p)) (highShift p) := by grind [mul_one, B.highDerivative.remove_profile, S.high_pos, pow_nonneg, S.H0_pos, S.high_le_coarse]

theorem mean_unnormalized : G.mean.WordBound 6 R (S.H0^(2*p)) (meanShift p) := by grind [mul_one, B.mean.remove_profile, S.mean_pos, pow_nonneg, S.H0_pos, S.mean_le_coarse]

theorem meanDerivative_unnormalized : G.meanDerivative.WordBound 6 R (S.H0^(2*p)) (meanShift p) := by grind [mul_one, B.meanDerivative.remove_profile, S.mean_pos, pow_nonneg, S.H0_pos, S.mean_le_coarse]

theorem corrector_unnormalized (hp : 1 ≤ p) : G.corrector.WordBound 6 R (S.H0^(2*p)) (highShift p) := by grind [mul_one, B.corrector.remove_profile, S.high_pos, pow_nonneg, S.H0_pos, S.high_le_coarse]

theorem correctorDerivative_unnormalized (hp : 1 ≤ p) :
    G.correctorDerivative.WordBound 6 R (S.H0^(2*p)) (highShift p) := by grind [mul_one, B.correctorDerivative.remove_profile, S.high_pos, pow_nonneg, S.H0_pos, S.high_le_coarse]

theorem pressure_unnormalized (hp : 1 ≤ p) : G.pressure.WordBound 6 R (S.H0^(2*p)) (highShift p) := by grind [mul_one, B.pressure.remove_profile, S.high_pos, pow_nonneg, S.H0_pos, S.high_le_coarse]

end EulerPacketCylinderField.ProfileBudget
