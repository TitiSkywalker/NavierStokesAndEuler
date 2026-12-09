module

public import Euler.QuadraticCauchy
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! Strong Cauchy convergence controlled by finitely many genuine norm observations. -/

namespace EulerQuadraticCauchy

open scoped Topology

/-- A finite family of Cauchy observations controlling squared differences forces a sequence to be Cauchy. -/
theorem cauchy_of_finite_quadratic_bound {X Y Z I} [Fintype I]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : I → ℕ → Y) (V : ℕ → Z)
    (hu : CauchySeq U) (hf : ∀ i, CauchySeq (F i))
    (hb : ∀ n m, ‖V n-V m‖^2 ≤ ‖U n-U m‖^2 + ∑ i, ‖F i n-F i m‖^2) : CauchySeq V := by
  apply cauchySeq_iff_tendsto_dist_atTop_0.2
  simp [dist_eq_norm]
  apply squeeze_zero (fun p => norm_nonneg (V p.1-V p.2))
    (fun p : ℕ×ℕ => Real.le_sqrt_of_sq_le (hb p.1 p.2))
  simpa [add_zero, Real.sqrt_zero] using ((show Tendsto (fun p => ‖U p.1-U p.2‖^2) atTop (𝓝 0) by
      simpa [dist_eq_norm, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ((cauchySeq_iff_tendsto_dist_atTop_0.1 hu).pow 2)).add (show Tendsto (fun p : ℕ×ℕ => ∑ i, ‖F i p.1-F i p.2‖^2) atTop (𝓝 0) by
          simpa [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => (show ∀ i, Tendsto (fun p : ℕ×ℕ => ‖F i p.1-F i p.2‖^2) atTop (𝓝 0) by
              intro i
              simpa [dist_eq_norm, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ((cauchySeq_iff_tendsto_dist_atTop_0.1 (hf i)).pow 2)) i))).sqrt

end EulerQuadraticCauchy
