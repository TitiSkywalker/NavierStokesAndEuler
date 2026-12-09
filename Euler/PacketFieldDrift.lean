module

public import Euler.LiftedVelocitySplit
public import Euler.PacketFieldMap
public import Euler.PacketFieldSobolevBudget
public import Aesop.BuiltinRules
public import Init.Coe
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual small drift budget from the packet's spatial and normal
word bounds, with the same radius and no full-velocity substitution. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set Finset EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSobolevDriftNorm EulerSobolevTransport EulerFunctionalVelocity
  EulerLiftedVelocitySplit EulerPacketProfileRecursion EulerPacketWeights
  EulerSobolevGevreyOperators EulerJetProductBounds EulerH6Pressure

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem toFieldTower_driftLevel_le (G : Field P T raw) κ (m : Space)
    s n (hn : n ≤ s) t :
    driftLevelNorm P n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * levelNorm P (toJet P (G.toFieldTower.realization s t)) n +
        levelNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) n := by
  rw [levelNorm_eq_words,levelNorm_eq_words,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  simp only [G.toFieldTower_word_map (normalComponentMap m) s n hn w t]
  exact velocityMap_L2_bound P κ m ((toJet P (G.toFieldTower.realization s t)).word w)

theorem toFieldTower_driftBlock_le (G : Field P T raw) κ (m : Space)
    s q n (hn : n+q ≤ s) t :
    driftBlockNorm P q n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * blockNorm P (toJet P (G.toFieldTower.realization s t)) q n +
        blockNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) q n := by
  unfold driftBlockNorm blockNorm
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  exact G.toFieldTower_driftLevel_le κ m s (n+r) (by have := mem_range.1 hr; omega) t

theorem toFieldTower_weightedDrift_le (G : Field P T raw) κ (m : Space)
    s q N (hN : N+q ≤ s) ρ (hρ : 0 < ρ) t :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
        (G.toFieldTower.realization s t) ≤
      3 * |κ| * weightedNorm P q N ρ (G.toFieldTower.realization s t) +
        weightedNorm P q N ρ ((G.map (normalComponentMap m)).toFieldTower.realization s t) := by
  unfold weightedDriftNorm weightedNorm
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  exact (mul_le_mul_of_nonneg_left
      (G.toFieldTower_driftBlock_le κ m s q n (by have := mem_range.1 hn; omega) t)
      (weight_pos hρ n).le).trans_eq (by ring)

/-- Separate word estimates for the full normalized vector and its actual
normal component give exactly the small transport budget needed by the
drift-preserving correction theorem. -/
theorem WordBound.toFieldTower_weightedDrift_le_two
    {G : Field P T raw} {q} {R A₀ A₁}
    (hG : G.WordBound q R A₀ 0) κ m
    (hNrm : (G.map (normalComponentMap m)).WordBound q R A₁ 0)
    (hR : 0 ≤ R) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    s N (hN : N+q ≤ s) ρ (hρ : 0 < ρ) (hsmall : ρ*R ≤ 1/2)
    t :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
      (G.toFieldTower.realization s t) ≤ 2 * (3 * |κ| * A₀ + A₁) := (G.toFieldTower_weightedDrift_le κ m s q N hN ρ hρ t).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (hG.toFieldTower_weightedNorm_le_two hR hA₀ s N hN ρ hρ hsmall t) (by positivity)) (hNrm.toFieldTower_weightedNorm_le_two hR hA₁ s N hN ρ hρ hsmall t)).trans_eq (by ring))

end EulerPacketCylinderField.Field
