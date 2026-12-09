module

public import Euler.IsometricActionCalculus
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! A true orbit derivative gives a global increment bound for a linear isometric action. -/

noncomputable section

namespace EulerIsometricAction

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sub_le_of_hasFDerivAt (τ : P → E →ₗᵢ[ℝ] E)
    (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u) (hzero : ∀ u, τ 0 u = u)
    u (D : P →L[ℝ] E) (h : HasFDerivAt (τ · u) D 0) a :
    ‖τ a u-u‖ ≤ ‖D‖*‖a‖ := by
  simpa [hzero, sub_zero] using ((convex_univ : Convex ℝ (Set.univ : Set P)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun b _ => (hasFDerivAt_all τ hadd u D h b).hasFDerivWithinAt)
      (fun b _ => (fun b ↦ show ‖(τ b).toContinuousLinearMap.comp D‖ ≤ ‖D‖ by
          apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro v
          simpa [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometry.norm_map] using D.le_opNorm v) b) (Set.mem_univ (0 : P)) (Set.mem_univ a))

end EulerIsometricAction
