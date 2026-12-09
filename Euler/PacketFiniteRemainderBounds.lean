module

public import Euler.PacketFiniteSumBounds
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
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

/-! Removing the literal leading coefficient before bounding the packet remainder. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerPacketPointJets EulerPacketProfileRecursion EulerFiniteGrades

variable {P T : ℝ} [Fact (0 < P)]

def evaluateRemainder (M : ℕ) (hM : 1 ≤ M) (κ : ℝ) (f : ℕ → VectorField)
    (G : ∀ i, Field P T (f i)) : Field P T (fieldSum M κ f-κ • f 1) := by
  let W := finsetSum ((range (M+1)).erase 1) (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))
  refine W.congr ?_
  intro t x θ
  change fieldSum M κ f (t,(x,θ))-κ • f 1 (t,(x,θ)) = _
  have he := sum_erase_add (range (M+1)) (fun i => κ^i • f i (t,(x,θ))) (mem_range.2 (by omega) : 1 ∈ range (M+1))
  rw [pow_one] at he
  change (∑ i ∈ range (M+1), κ^i • f i (t,(x,θ)))-κ • f 1 (t,(x,θ)) = _
  simp [Finset.sum_apply,Pi.smul_apply]
  exact (eq_sub_iff_add_eq.2 he).symm

attribute [local simp] lowHighEnvelope

theorem wordBound_evaluateRemainder N (hN : 1 ≤ N) κ B C₂
    (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hsmall : κ*B ≤ 1/2)
    f (G : ∀ i, Field P T (f i)) q R (hR : 0 ≤ R)
    (hzero : ∀ (t : Icc (0 : ℝ) T) x θ, f 0 (t,(x,θ))=0)
    (htwo : (G 2).WordBound q R C₂ 0)
    (htail : ∀ n, 3 ≤ n → n ≤ N+1 → (G n).WordBound q R (B^(n+1)) 0) :
    (evaluateRemainder (N+1) (by omega) κ f G).WordBound q R (κ^2*C₂+2*B*(κ*B)^3) 0 := by
  have hs := wordBound_finsetSum ((range (N+1+1)).erase 1)
    (fun i => κ^i • f i) (fun i => (G i).smul (κ^i))
    (fun i => κ^i*lowHighEnvelope B 0 C₂ i) (fun i hi => by
      simpa only [abs_of_nonneg (pow_nonneg hκ i)] using ((show ∀ i ∈ (range (N+1+1)).erase 1,
      (G i).WordBound q R (lowHighEnvelope B 0 C₂ i) 0 by
          intro i hi
          have hi1 := (mem_erase.1 hi).1
          have him := mem_range.1 (mem_erase.1 hi).2
          by_cases hi0 : i=0
          · subst i
            simpa only [lowHighEnvelope,ite_true] using wordBound_of_zero (G 0) hzero q R 0
          · by_cases hi2 : i=2
            · subst i
              simpa only [lowHighEnvelope,show ¬(2:ℕ)=0 by omega,show ¬(2:ℕ)=1 by omega,
                ite_false,ite_true] using htwo
            · simpa only [lowHighEnvelope,ite_eq_right hi0,ite_eq_right hi1,ite_eq_right hi2] using
                htail i (by omega) (by omega)) i hi).smul (κ^i))
  rw [(sum_erase (range (N+1+1)) (by simp) : (∑ i ∈ (range (N+1+1)).erase 1, κ^i*lowHighEnvelope B 0 C₂ i) =
      ∑ i ∈ range (N+1+1), κ^i*lowHighEnvelope B 0 C₂ i)] at hs
  have hb := weighted_low_high_sum_le N hN κ B 0 C₂ hκ hB hsmall (lowHighEnvelope B 0 C₂)
    (by simp) (by simp) (by simp)
    (fun n hn _ => by simp [show n≠0 by omega,show n≠1 by omega,show n≠2 by omega])
  simp only [mul_zero,zero_add] at hb
  exact (hs.mono_amplitude hR hb).of_path_eq _ rfl

end EulerPacketCylinderField.Field
