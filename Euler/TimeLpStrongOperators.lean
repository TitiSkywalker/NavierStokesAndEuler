module

public import Euler.TimeLpMap
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter

@[expose] public section

/-! Genuine strong operator approximation on Bochner L² time spaces. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly bounded strong operator approximation converges on every actual Bochner L² time field. -/
theorem strong_operator_timeLp_tendsto T (A : ℕ → E →L[ℝ] E) M
    (hA : ∀ n x, ‖A n x‖ ≤ M*‖x‖)
    (hlim : ∀ x, Tendsto (A · x) atTop (𝓝 x))
    (u : TimeLp T E) :
    Tendsto (fun n => (A n).compLpL 2 (timeMeasure T) u) atTop (𝓝 u) := by
  let F := fun n t => ‖A n (u t)-u t‖^2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using ((show Tendsto (fun n => ‖(A n).compLpL 2 (timeMeasure T) u-u‖^2) atTop (𝓝 (0 : ℝ)) by
      simpa [(fun n ↦ show ‖(A n).compLpL 2 (timeMeasure T) u-u‖^2 = ∫ t, F n t ∂timeMeasure T by
          rw [norm_sq_eq_integral]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_sub ((A n).compLpL 2 (timeMeasure T) u) u,
            (A n).coeFn_compLpL u] with t hs ha
          rw [hs, Pi.sub_apply, ha]), integral_zero] using (tendsto_integral_of_dominated_convergence ((M+1)^2*‖u ·‖^2)
              (show ∀ n, AEStronglyMeasurable (F n) (timeMeasure T) by
                  intro n
                  exact (((A n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
                    (Lp.aestronglyMeasurable u)).norm.pow 2) (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u) : Integrable (‖u ·‖^2) (timeMeasure T)).const_mul ((M+1)^2)) (fun n => Eventually.of_forall ((show ∀ n t, ‖F n t‖ ≤ (M+1)^2*‖u t‖^2 by
                  intro n t
                  have hn := (norm_sub_le (A n (u t)) (u t)).trans (add_le_add (hA n (u t)) le_rfl)
                  change ‖‖A n (u t)-u t‖^2‖ ≤ _
                  rw [Real.norm_of_nonneg (sq_nonneg _)]
                  nlinarith [norm_nonneg (A n (u t)-u t), norm_nonneg (u t)]) n))
              (Eventually.of_forall (show ∀ t, Tendsto (F · t) atTop (𝓝 (0 : ℝ)) by
                  intro t
                  simpa [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using (((hlim (u t)).sub_const (u t)).norm.pow 2))))).sqrt)

end EulerTimeLp
