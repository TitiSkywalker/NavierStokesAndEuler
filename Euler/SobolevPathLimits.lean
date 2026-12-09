module

public import Euler.ViscosityCauchy
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
open Filter

@[expose] public section

/-! Genuine norm, trace, and divergence constraints persist under actual uniform Sobolev limits. -/

noncomputable section

namespace EulerSobolevPathLimits

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerViscosityCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group on the actual Sobolev path values. -/
local instance pathLimitGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- The inherited real normed space on the actual Sobolev path values. -/
local instance pathLimitSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual Sobolev restriction is contractive for the uniform time-path norm. -/
theorem restrict_path_norm {s q} (hq : q ≤ s) T
    u :
    ‖(restrictOperator period hq).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u)).2
  intro t
  exact (restrictOperator_bound period hq (u t)).trans (u.norm_coe_le_norm t)

/-- Uniform state bounds persist at the actual strong Sobolev limit. -/
theorem limit_norm_bound {q} T R
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) v
    (h : Tendsto u atTop (𝓝 v)) (hu : ∀ n, ‖u n‖ ≤ R) : ‖v‖ ≤ R := le_of_tendsto ((continuous_norm.tendsto v).comp h : Tendsto (‖u ·‖) atTop (𝓝 ‖v‖)) (Eventually.of_forall hu)

/-- A fixed zero trace is preserved by actual uniform Sobolev convergence. -/
theorem limit_zero_trace {q} T t
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) v
    (h : Tendsto u atTop (𝓝 v)) (hu : ∀ n, u n t = 0) : v t = 0 := tendsto_nhds_unique (((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h) (tendsto_const_nhds.congr (fun n => (hu n).symm) : Tendsto (u · t) atTop (𝓝 (0 : SobolevSpace period q)))

/-- The genuine lifted divergence constraint is closed under actual uniform Sobolev convergence. -/
theorem limit_divergenceFree {q} T κ m
    (u : ℕ → C(Icc (0 : ℝ) T,SobolevSpace period q)) v
    (h : Tendsto u atTop (𝓝 v))
    (hu : ∀ n t, value period (u n t) ∈ divergenceFreeSpace period κ m) t :
    value period (v t) ∈ divergenceFreeSpace period κ m := (Submodule.isClosed_orthogonal (gradientSpace period κ m)).mem_of_tendsto ((valueOperator period q).continuous.tendsto (v t) |>.comp
      (((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp h))
    (Filter.Eventually.of_forall (fun n => hu n t))

end EulerSobolevPathLimits
