module

public import Euler.PacketPrimaryRegularity
public import Euler.PacketBudgetTimeChange
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! Profile budgets and their actual path witnesses transport across equal time endpoints. -/

noncomputable section

namespace EulerPacketCylinderField.ProfileBudget

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketTimeProfile

theorem changeTime {P T T'} [Fact (0 < P)] {hT} {support}
    {a} {G : ProfileRegularity P T hT support a}
    {S} {R} {p}
    (B : ProfileBudget G S R p) h (hT' : 0 ≤ T') :
    ProfileBudget (G.changeTime h hT') (S.changeTime h) R p := by
  subst T'
  exact B

end EulerPacketCylinderField.ProfileBudget

namespace EulerPacketTimeProfile.Scales

open Set EulerPacketCylinderField

theorem growth_changeTime {T T'} (S : Scales (Icc (0 : ℝ) T)) (h : T=T') :
    (S.changeTime h).growth = timeProfileChange S.growth h := by
  subst T'
  rfl

end EulerPacketTimeProfile.Scales
