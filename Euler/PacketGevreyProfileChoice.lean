module

public import Euler.PacketBudgetTimeChange
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! One positive growth profile and one scalar amplitude determine all grade profiles. -/

noncomputable section

namespace EulerPacketCylinderField

open Set

theorem timeProfileChange_smul {T T'} g (h : T = T') (c : ℝ) :
    timeProfileChange (c • g) h = c • timeProfileChange g h := by
  subst T'
  rfl

end EulerPacketCylinderField

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

theorem high_timeProfile_eq {T T'} (S : Scales (Icc (0 : ℝ) T))
    h (g : C(Icc (0 : ℝ) T',ℝ)) α
    (hgrowth : timeProfileChange S.growth h = α • g) p :
    timeProfileChange (S.high p) h = (α*meanScale S.H0 p) • g := by
  rw [(fun {K : Type} [TopologicalSpace K] (S : Scales K) p ↦ show S.high p = meanScale S.H0 p • S.growth by
      apply ContinuousMap.ext
      intro t
      change S.growth t*meanScale S.H0 p = meanScale S.H0 p*S.growth t
      exact mul_comm _ _),timeProfileChange_smul,hgrowth,smul_smul,mul_comm]

def ofTimeProfile {T T' : ℝ} (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
    (h : T = T') (α : ℝ) (hα : 0 < α) : Scales (Icc (0 : ℝ) T') :=
  ofGrowth (α • timeProfileChange g h)
    (fun t => mul_pos hα (timeProfileChange_pos g hg h t))

theorem ofTimeProfile_growth {T T'} g hg
    (h : T = T') α hα :
    timeProfileChange (ofTimeProfile g hg h α hα).growth h.symm = α • g := by aesop

theorem gradeFactor_pos {K} [TopologicalSpace K] (S : Scales K)
    α (hα : 0 < α) p : 0 < α*meanScale S.H0 p :=
  mul_pos hα (meanScale_pos S.H0 S.H0_pos p)

end EulerPacketTimeProfile.Scales
