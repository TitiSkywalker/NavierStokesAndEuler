module

public import NavierStokes.SharpMeanJetBounds
public import NavierStokes.ActualPhysicalStageBounds
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

noncomputable section
namespace NavierStokes.ActualPhysicalStageBounds.MeanInput
open Set Function Filter ProblemStatement
open SharpMeanJetBounds SharpPhysicalCarrier
open scoped Topology ContDiff

private theorem common_loss_bound {h degree q C α} {m k}
    (hh : 0 ≤ h) (hdegree : degree ≤ 2*CoordinateAlgebra.A h) (hkm : k ≤ m+1)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 ≤ C) N :
    C*q^(h*α-meanLoss h degree k)*(1+|Real.log q|)^N ≤
      C*q^(h*α-physicalLoss h m)*(1+|Real.log q|)^N := by
  have hk : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hkm
  have hm : 0 ≤ (m:ℝ)+1 := by positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq hq1 (show h*α-physicalLoss h m ≤ h*α-meanLoss h degree k by
        unfold physicalLoss meanLoss derivativeCost
        nlinarith only [hh, hdegree, hkm, hk, hm])) hC) (by positivity)

end NavierStokes.ActualPhysicalStageBounds.MeanInput
