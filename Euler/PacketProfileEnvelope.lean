module

public import Euler.ElapsedTimePathWeight
public import Euler.PacketGevreyProfileChoice
public import Euler.PacketProfileBudget
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! The actual grade scale is controlled by the source bound on `alpha*g`.
No reciprocal of alpha or extremum ratio of g enters this estimate. -/

noncomputable section

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

theorem ofGrowth_H0_le {K} [TopologicalSpace K] [CompactSpace K]
    (g : C(K,ℝ)) hg B (hB : 1 ≤ B)
    (hbound : ∀ t, g t ≤ B) : (ofGrowth g hg).H0 ≤ B := by
  apply max_le hB
  apply (ContinuousMap.norm_le g (zero_le_one.trans hB)).2
  intro t
  simpa [Real.norm_eq_abs,abs_of_pos (hg t)] using hbound t

theorem ofTimeProfile_H0_le {T T'} g
    hg (h : T = T') α hα
    B (hB : 1 ≤ B) (hbound : ∀ t, α*g t ≤ B) :
    (ofTimeProfile g hg h α hα).H0 ≤ B := by
  subst T'
  exact ofGrowth_H0_le (α • g) (fun t => mul_pos hα (hg t)) B hB hbound

end EulerPacketTimeProfile.Scales

namespace EulerElapsedTimePathGluing

open Set

theorem smul_profile_le S τ hτ0 hτS
    g
    (hg0 : g ⟨0,le_rfl,sub_nonneg.2 hτS⟩ = 1)
    α B (hα : α ≤ B) (hbound : ∀ t, α*g t ≤ B)
    t : α*profile S τ hτ0 hτS g hg0 t ≤ B := by
  by_cases ht : (t : ℝ) ≤ τ
  · rw [profile_left S τ hτ0 hτS g hg0 ⟨t,t.property.1,ht⟩,mul_one]
    exact hα
  · rw [profile_right S τ hτ0 hτS g hg0 ⟨t,(not_le.1 ht).le,t.property.2⟩]
    exact hbound _

end EulerElapsedTimePathGluing
