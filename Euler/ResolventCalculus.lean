module

public import Euler.EulerProof
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! Local boundedness, continuity, and differentiation derived from an exact operator resolvent identity. -/

noncomputable section

namespace EulerResolventCalculus

open scoped Topology

variable {R : Type*} [NormedRing R]

/-- Continuity of the coefficient operator implies continuity of actual resolvents, with no separate inverse-continuity assumption. -/
theorem continuousAt_of_resolvent {α} [TopologicalSpace α] (P M : α → R)
    (hres : ∀ s t, P s - P t = P s * ((M t - M s) * P t)) t
    (hM : ContinuousAt M t) : ContinuousAt P t := by
  have hB : Tendsto (‖M t - M ·‖) (𝓝 t) (𝓝 0) := by
    simpa [sub_self, norm_zero] using (hM.const_sub (M t)).norm
  have hA : ∀ᶠ s in 𝓝 t, ‖M t - M s‖ * ‖P t‖ ≤ 1 / 2 := ((show Tendsto (‖M t - M ·‖ * ‖P t‖) (𝓝 t) (𝓝 0) by simpa [zero_mul] using hB.mul_const ‖P t‖).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hA.mono fun s hs => (fun (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
      (hA : ‖M - N‖ * ‖P‖ ≤ 1 / 2) ↦ show ‖Q - P‖ ≤ (2 * ‖P‖ ^ 2) * ‖M - N‖ by
        rw [hres]
        calc
          ‖Q * ((M - N) * P)‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
          _ ≤ (2 * ‖P‖) * (‖M - N‖ * ‖P‖) :=
            mul_le_mul_of_nonneg_right ((show ‖Q‖ ≤ 2 * ‖P‖ by
                have hC : ‖Q - P‖ ≤ ‖Q‖ / 2 :=
                  (show ‖Q - P‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) by
                      rw [hres]
                      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))).trans ((mul_le_mul_of_nonneg_left hA (norm_nonneg Q)).trans_eq (by ring))
                have hD : ‖Q‖ ≤ ‖Q - P‖ + ‖P‖ := by grind [sub_add_cancel, norm_add_le]
                linarith)) (mul_nonneg (norm_nonneg _) (norm_nonneg P))
          _ = _ := by ring) (P t) (P s) (M t) (M s) (hres s t) hs : ∀ᶠ s in 𝓝 t, ‖P s - P t‖ ≤ (2 * ‖P t‖ ^ 2) * ‖M t - M s‖) (show Tendsto ((2 * ‖P t‖ ^ 2) * ‖M t - M ·‖) (𝓝 t) (𝓝 0) by simpa [mul_zero] using hB.const_mul (2 * ‖P t‖ ^ 2))

variable [NormedAlgebra ℝ R]

end EulerResolventCalculus
