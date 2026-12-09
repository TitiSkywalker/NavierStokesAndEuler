module

public import Euler.CylinderViscousEnergy
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! Removal of square-root regularization in actual finite metric-energy integral inequalities. -/

noncomputable section

namespace EulerMetricRootLimit

open MeasureTheory Set Real InnerProductSpace EulerNoncompactTransport EulerFiniteMetricEnergy
open scoped Topology

/-- A regularized square root differs from the nonnegative root by at most the regularization. -/
theorem regularized_root_le q δ (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    √(q + δ ^ 2) ≤ √q + δ := by
  apply sqrt_le_iff.2
  refine ⟨add_nonneg (sqrt_nonneg q) hδ, ?_⟩
  have hsq := sq_sqrt hq
  have hp := mul_nonneg (sqrt_nonneg q) hδ
  linarith

/-- The canonical positive regularization sequence converges at every quadratic energy value. -/
theorem regularized_root_tendsto q :
    Tendsto (fun n => √(q + cutoffScale n ^ 2)) atTop (𝓝 (√q)) := by
  exact (continuous_sqrt.tendsto q).comp (show Tendsto (q + cutoffScale · ^ 2) atTop (𝓝 q) by
      simpa [zero_pow (by decide : 2 ≠ 0), add_zero] using
        (tendsto_const_nhds.add (cutoffScale_tendsto.pow 2)))

end EulerMetricRootLimit
