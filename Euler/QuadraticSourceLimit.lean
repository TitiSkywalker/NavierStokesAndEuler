module

public import Euler.QuadraticSource
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Euler.VolterraConvolution
open Filter

@[expose] public section

/-! The actual pressure-projected quadratic source passes to uniform Sobolev path limits. -/

noncomputable section

namespace EulerQuadraticSourceLimit

open Set EulerQuadraticSource EulerVolterraConvolution
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The literal quadratic source evaluated along an actual continuous state path. -/
def sourcePath {T : ℝ} (C : Coefficients (Icc (0 : ℝ) T) X Y) (u : C(Icc (0 : ℝ) T,X)) :
    C(Icc (0 : ℝ) T,Y) := pathNonlinearity T C.apply C.continuous u

/-- The actual nonlinear source map obeys the proved ball Lipschitz bound in uniform path norm. -/
theorem sourcePath_sub_bound {T} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    R (hR : 0 ≤ R) u v (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖sourcePath C u-sourcePath C v‖ ≤ C.ballLipschitz R*‖u-v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (C.ballLipschitz_nonneg R hR) (norm_nonneg (u-v)))).2
  intro t
  exact (C.apply_sub_bound R hR t (u t) (v t)
      ((u.norm_coe_le_norm t).trans hu) ((v.norm_coe_le_norm t).trans hv)).trans (mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t) (C.ballLipschitz_nonneg R hR))

/-- Uniform convergence of actual bounded state paths gives uniform convergence of the literal quadratic source paths. -/
theorem sourcePath_tendsto {T} (C : Coefficients (Icc (0 : ℝ) T) X Y)
    R (hR : 0 ≤ R) (u : ℕ → C(Icc (0 : ℝ) T,X)) v
    (hu : ∀ n, ‖u n‖ ≤ R) (hv : ‖v‖ ≤ R) (h : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => sourcePath C (u n)) atTop (𝓝 (sourcePath C v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => sourcePath_sub_bound C R hR (u n) v (hu n) hv)
  simpa [mul_zero] using h.const_mul (C.ballLipschitz R)

end EulerQuadraticSourceLimit
