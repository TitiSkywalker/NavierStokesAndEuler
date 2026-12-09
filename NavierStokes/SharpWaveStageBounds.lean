module

public import NavierStokes.SharpPhysicalCopyBounds
public import NavierStokes.PhysicalStageBounds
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
namespace NavierStokes.PhysicalStageBounds.WaveData
open Set Function Filter ProblemStatement
open SharpPhysicalCarrier
open scoped Topology ContDiff BigOperators

private theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

variable {h : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K J : Type*}

private theorem common_loss_bound {α σ q C} {m k : ℕ}
    (hh : 0 ≤ h) (hσ : -(2*CoordinateAlgebra.A h) ≤ σ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 ≤ C) (hkm : k ≤ m+1) N :
    C*q^(h*α+σ-(k:ℝ)*derivativeCost h)*(1+|Real.log q|)^N ≤
      C*q^(h*α-physicalLoss h m)*(1+|Real.log q|)^N := by
  have hA : 0 ≤ derivativeCost h := by unfold derivativeCost; linarith
  have hk : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hkm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq hq1 (show h*α-physicalLoss h m ≤ h*α+σ-(k:ℝ)*derivativeCost h by
        unfold physicalLoss
        nlinarith only [hh, hσ, hkm, hA, hk])) hC) (by positivity)

end NavierStokes.PhysicalStageBounds.WaveData
