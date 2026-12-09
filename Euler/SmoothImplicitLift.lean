module

public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! A continuous, already constructed solution of a smooth identity is
smooth when the derivative in its value variable is invertible. The local
inverse theorem proves regularity; no new solution is postulated. -/

noncomputable section

open Filter Function
open scoped Topology ContDiff

namespace EulerSmoothImplicitLift
open scoped Topology ContDiff

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffAt_of_identity
    Y G H (x : P) n
    (hn : n ≠ 0) (hY : ContinuousAt Y x)
    (hG : ContDiffAt ℝ n G (Y x)) (hH : ContDiffAt ℝ n H x)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt G (L : E →L[ℝ] F) (Y x))
    (heq : ∀ y, G (Y y) = H y) : ContDiffAt ℝ n Y x := by
  let J := hG.localInverse hL hn
  exact ((show ContDiffAt ℝ n J (H x) by
      rw [← heq x]
      exact hG.to_localInverse hL hn).comp x hH).congr_of_eventuallyEq (show Y =ᶠ[𝓝 x] J ∘ H by
      filter_upwards [hY.tendsto.eventually ((hG.hasStrictFDerivAt' hL hn).eventually_left_inverse : ∀ᶠ z in 𝓝 (Y x), J (G z) = z)] with y hy
      change Y y = J (H y)
      rw [← heq y]
      exact hy.symm)

end EulerSmoothImplicitLift
