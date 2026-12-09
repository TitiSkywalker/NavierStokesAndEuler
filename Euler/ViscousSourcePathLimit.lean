module

public import Euler.ViscosityDefect
public import Euler.QuadraticSourceLimit
public import Euler.SobolevPathLimits
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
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
open Filter


local instance _root_.EulerCylinderSobolevSpace.instShortcutContinuousAddSobolevSpace_Euler_ViscousSourcePathLimit (period : ℝ) [Fact (0 < period)] (q : ℕ) : ContinuousAdd ↥(EulerCylinderSobolevSpace.SobolevSpace period q) := inferInstance

@[expose] public section

/-! Strong convergence of the actual nonlinear and viscous right-hand sides. -/

noncomputable section

namespace EulerViscousSourcePathLimit

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerQuadraticSource EulerQuadraticSourceLimit EulerSobolevPathLimits
  EulerViscosityDefect EulerViscosityCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on each actual Sobolev value space. -/
local instance sourceLimitGroup (s : ℕ) : NormedAddCommGroup (SobolevSpace period s) := inferInstance

/-- The inherited real normed space on each actual Sobolev value space. -/
local instance sourceLimitSpace (s : ℕ) : NormedSpace ℝ (SobolevSpace period s) := inferInstance

/-- The literal continuous viscous right-hand side with the source evaluated one Sobolev order lower. -/
def viscousSourcePath {q : ℕ} (hq : 2 ≤ (q+1)+1) (ν T : ℝ)
    (C : Coefficients (Icc (0 : ℝ) T) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1))) :
    C(Icc (0 : ℝ) T,LiftL2 period) :=
  viscousDefect period hq ν T u + valuePath period T
    (sourcePath C ((truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u))

/-- Uniformly bounded strongly convergent states have convergent actual nonlinear-viscous right-hand sides. -/
theorem viscousSourcePath_tendsto {q} hq T
    C
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period ((q+1)+1)))
    e M (huM : ∀ n, ‖u n‖ ≤ M)
    (hconv : Tendsto (fun n => (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      atTop (𝓝 e)) :
    Tendsto (fun n => viscousSourcePath period hq (viscositySequence n) T C (u n))
      atTop (𝓝 (valuePath period T (sourcePath C e))) := by
  let v := fun n => (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)
  have hvM : ∀ n, ‖v n‖ ≤ M := fun n =>
    (restrict_path_norm period (by omega : q+1 ≤ (q+1)+1) T (u n)).trans (huM n)
  simpa only [viscousSourcePath,valuePath,Function.comp_def,zero_add] using (viscousDefect_tendsto_zero period hq T M u huM).add (((valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.tendsto
      (sourcePath C e) |>.comp (sourcePath_tendsto C M ((norm_nonneg (u 0)).trans (huM 0) : 0 ≤ M) v e hvM (limit_norm_bound period T M v e hconv hvM : ‖e‖ ≤ M) hconv))

/-- Strong convergence after restriction preserves the underlying continuous L² path. -/
theorem valuePath_tendsto_of_truncate {q} T
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    e
    (hconv : Tendsto (fun n => (truncateOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))
      atTop (𝓝 e)) :
    Tendsto (fun n => valuePath period T (u n)) atTop (𝓝 (valuePath period T e)) :=
  ((valueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.tendsto e |>.comp hconv

end EulerViscousSourcePathLimit
