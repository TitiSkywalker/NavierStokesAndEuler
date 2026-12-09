module

public import Euler.WeightedCylinderEnergy
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Exact triangle inequalities for the actual finite Hilbert forcing families. -/

noncomputable section

namespace EulerWeightedForcingAlgebra

open EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerPacketWeights

variable {α β H : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup H]

/-- Weighted forcing is subadditive without any cardinality factor. -/
theorem weightedForcingSum_add_le ρ (hρ : 0 < ρ) order (f g : α → β → H) :
    weightedForcingSum ρ order (f+g) ≤ weightedForcingSum ρ order f + weightedForcingSum ρ order g := by
  unfold weightedForcingSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left ((fun (v w : β → H) ↦ show familyNorm (v+w) ≤ familyNorm v + familyNorm w by
      apply Real.sqrt_le_iff.2
      refine ⟨add_nonneg (familyNorm_nonneg v) (familyNorm_nonneg w), ?_⟩
      have hsq : familySquaredNorm (v+w) ≤ ∑ i, (‖v i‖+‖w i‖)^2 := by
        apply sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2
      rw [(show (∑ i, (‖v i‖+‖w i‖)^2) =
          familySquaredNorm v + 2*(∑ i, ‖v i‖*‖w i‖) + familySquaredNorm w by
          simp [familySquaredNorm, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl (fun i _ => by ring))] at hsq
      have hcs := family_cauchy_schwarz v w
      have hv := familyNorm_sq v
      have hw := familyNorm_sq w
      linarith) (f i) (g i)) (weight_pos hρ (order i)).le).trans_eq (mul_add ..)

/-- Weighted forcing is invariant under the overall sign. -/
theorem weightedForcingSum_neg ρ order (f : α → β → H) :
    weightedForcingSum ρ order (-f) = weightedForcingSum ρ order f := by simp [weightedForcingSum, Pi.neg_apply, familyNorm, familySquaredNorm, norm_neg]

end EulerWeightedForcingAlgebra
