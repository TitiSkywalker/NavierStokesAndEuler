module

public import Euler.PacketBaseGuardScales
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Numerical absorption in the sharp gradient and Hessian bounds,
and the common localized coercivity guard for all nested horizons. -/

noncomputable section

namespace EulerPacketLowBoundPropagation

open Real EulerPacketBaseGuardScales

theorem gradient_bound (CM hprev hchild g b e : ℝ)
    (hCM : 4 ≤ CM) (hp : 1 ≤ hprev) (hc : 1 ≤ hchild)
    (hscale : hprev^2 ≤ hchild/4) (hg : 4*g ≤ CM)
    (hbad : hchild*b+e ≤ 1) :
    CM*hprev+hchild*(g+b)+e ≤ CM*hchild := by
  linarith only [(mul_le_mul_of_nonneg_left (show hprev ≤ hchild/4 by linarith only [hp,hscale,sq_nonneg (hprev-1)]) (show 0 ≤ CM by linarith only [hCM])),(mul_le_mul_of_nonneg_right hg (zero_le_one.trans hc)),hbad,(show 4 ≤ CM*hchild by nlinarith only [hCM,hc])]

theorem hessian_bound (CM CH hprev hold hchild g b e : ℝ)
    (hCH : 4 ≤ CH) (hp : 1 ≤ hprev) (hc : 1 ≤ hchild)
    (hhold : hold ≤ hprev) (hscale : hprev^2 ≤ hchild/4)
    (hg : 8*CM*g ≤ CH) (hbad : 2*CM*hprev*hchild*b+e ≤ 1) :
    CH*hprev*hold+2*CM*hprev*hchild*(g+b)+e ≤ CH*hchild*hprev := by
  have hA : 0 ≤ CH := by linarith only [hCH]
  have hB : 1 ≤ hchild*hprev := one_le_mul_of_one_le_of_one_le hc hp
  linarith only [(mul_le_mul_of_nonneg_left hhold (mul_nonneg hA (zero_le_one.trans hp))),(mul_le_mul_of_nonneg_left hscale hA),(mul_le_mul_of_nonneg_right hg (zero_le_one.trans hB)),(mul_le_mul_of_nonneg_left hp (mul_nonneg hA (zero_le_one.trans hc))),hbad,(show 4 ≤ CH*(hchild*hprev) by nlinarith only [hCH,hB])]

theorem localized_cost_le J X K Be Bc Kcap Becap CM Cboundary T
    (hK : 0 ≤ K) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hT : 0 ≤ T)
    (hC : 0 ≤ Cboundary) (hr : 0 ≤ baseRadius X)
    (hKT : K ≤ Kcap) (hBeT : Be ≤ Becap) (hBcT : Bc ≤ CM*X^1000+2)
    (hTS : T ≤ baseHorizon J X) :
    K*(T^2/2)+Be*T+Cboundary*Bc*(baseRadius X)^3*T ≤
      baseGuardCost J Kcap Becap CM Cboundary X := by
  have hD := hK.trans hKT
  have hB := hBe.trans hBeT
  have hA := hBc.trans hBcT
  unfold baseGuardCost
  gcongr

theorem localized_guard J X K Be Bc Kcap Becap CM Cboundary T
    (hK : 0 ≤ K) (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hT : 0 ≤ T)
    (hC : 0 ≤ Cboundary) (hr : 0 ≤ baseRadius X)
    (hKT : K ≤ Kcap) (hBeT : Be ≤ Becap) (hBcT : Bc ≤ CM*X^1000+2)
    (hTS : T ≤ baseHorizon J X)
    (hbase : baseGuardCost J Kcap Becap CM Cboundary X ≤ 1/2) :
    K*(T^2/2)+Be*T+Cboundary*Bc*(baseRadius X)^3*T ≤ 1/2 :=
  (localized_cost_le J X K Be Bc Kcap Becap CM Cboundary T
    hK hBe hBc hT hC hr hKT hBeT hBcT hTS).trans hbase

end EulerPacketLowBoundPropagation
