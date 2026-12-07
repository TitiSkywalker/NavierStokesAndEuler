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

@[expose] public section

noncomputable section
namespace NavierStokes.SharpPhysicalPhase
open Set Function
open ProblemStatement PhysicalGraphBounds SharpPhaseJetAlgebra
open scoped ContDiff

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private noncomputable def polarMap (κ : Plane → Plane) (n : ℕ) : SpaceTime → Plane :=
  κ ∘ scaledRadial n

private noncomputable def slowMap (κ : Plane → Plane) (h : ℝ) (n : ℕ) (w : SpaceTime) : Slow :=
  ((polarMap κ n w).1, liftZT (physicalLift h n w))

private theorem pow_scale {h : ℝ} (hh : 0 ≤ h) (n k : ℕ) :
    (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ k ≤
      (ChartScales.Q n ^ (-(1 + h))) ^ k := by
  apply pow_le_pow_left₀ (Real.rpow_nonneg (ChartScales.Q_pos n).le _)
  exact Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n) (ChartScales.Q_le_one n)
    (by linarith)

private theorem scale_one {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    1 ≤ ChartScales.Q n ^ (-(1+h)) := by
  have he := Real.rpow_le_rpow_of_exponent_ge (ChartScales.Q_pos n)
    (ChartScales.Q_le_one n) (show -(1+h) ≤ 0 by linarith)
  simpa only [Real.rpow_zero] using he

private theorem norm_jet_add_le {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => f z + g z) w‖ ≤
      ‖iteratedFDeriv ℝ k f w‖ + ‖iteratedFDeriv ℝ k g w‖ := by
  rw [fun_iteratedFDeriv_add_apply (hf.contDiffAt.of_le (nat_le_infty k))
    (hg.contDiffAt.of_le (nat_le_infty k))]
  exact norm_add_le _ _

private theorem norm_jet_sub_le {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => f z - g z) w‖ ≤
      ‖iteratedFDeriv ℝ k f w‖ + ‖iteratedFDeriv ℝ k g w‖ := by
  rw [fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (nat_le_infty k))
    (hg.contDiffAt.of_le (nat_le_infty k))]
  exact norm_sub_le _ _

end NavierStokes.SharpPhysicalPhase
