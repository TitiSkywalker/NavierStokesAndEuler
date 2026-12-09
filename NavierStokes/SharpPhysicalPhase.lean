module

public import NavierStokes.SharpGraphBounds
public import NavierStokes.SharpPhaseJetAlgebra
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
open Real

@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhysicalPhase
open Set Function
open ProblemStatement PhysicalGraphBounds SharpPhaseJetAlgebra
open scoped ContDiff

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

private noncomputable def polarMap (κ : Plane → Plane) (n : ℕ) : SpaceTime → Plane :=
  κ ∘ scaledRadial n

private noncomputable def slowMap (κ : Plane → Plane) (h : ℝ) (n : ℕ) (w : SpaceTime) : Slow :=
  ((polarMap κ n w).1, liftZT (physicalLift h n w))

private theorem pow_scale {h : ℝ} (hh : 0 ≤ h) n k :
    (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ k ≤
      (ChartScales.Q n ^ (-(1 + h))) ^ k := by grind [pow_le_pow_left₀, rpow_nonneg, ChartScales.Q_pos, rpow_le_rpow_of_exponent_ge, ChartScales.Q_le_one]

private theorem scale_one {h : ℝ} (hh : 0 ≤ h) n :
    1 ≤ ChartScales.Q n ^ (-(1+h)) := by
  simpa [rpow_zero] using (rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n)
      (ChartScales.Q_le_one n) (show -(1+h) ≤ 0 by linarith))

private theorem norm_jet_add_le {E V} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) w k :
    ‖iteratedFDeriv ℝ k (fun z => f z + g z) w‖ ≤
      ‖iteratedFDeriv ℝ k f w‖ + ‖iteratedFDeriv ℝ k g w‖ := by simp [fun_iteratedFDeriv_add_apply, hf.contDiffAt.of_le, nat_le_infty, hg.contDiffAt.of_le, norm_add_le]

private theorem norm_jet_sub_le {E V} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) w k :
    ‖iteratedFDeriv ℝ k (fun z => f z - g z) w‖ ≤
      ‖iteratedFDeriv ℝ k f w‖ + ‖iteratedFDeriv ℝ k g w‖ := by simp [fun_iteratedFDeriv_sub_apply, hf.contDiffAt.of_le, nat_le_infty, hg.contDiffAt.of_le, norm_sub_le]

end NavierStokes.SharpPhysicalPhase
