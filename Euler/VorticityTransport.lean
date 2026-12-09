module

public import Init.BinderPredicates
public import Init.Core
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
public import Init.Tactics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real

@[expose] public section

/-!
# Vorticity support along ordinary particle trajectories

The ODE lemma only needs a bound on the coefficient along one compact
trajectory. It does not assume a spatially uniform bound on the velocity or
its derivatives. The transport theorem below uses an ordinary differential
equation for vorticity, not a prescribed support condition.
-/

noncomputable section

open Set InnerProductSpace
open scoped Topology

namespace Euler.ComparatorBridge
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Uniqueness of the zero solution of a continuous linear ODE, allowing only
interior derivatives and continuity at the two endpoints. -/
theorem linearODE_eq_zero w (B : ℝ → E →L[ℝ] E) T
    (hw : ContinuousOn w (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt w (B t (w t)) t)
    (hzero : w 0 = 0) t (ht : t ∈ Icc 0 T) : w t = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hB).isBounded.exists_norm_le
  let q : ℝ → ℝ := fun r => exp (-(2 * K) * r) * ‖w r‖ ^ 2
  have hq : ContinuousOn q (Icc 0 T) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hw.norm.pow 2)
  have hqd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt q
        (exp (-(2 * K) * r) *
          (2 * ⟪w r, B r (w r)⟫_ℝ - 2 * K * ‖w r‖ ^ 2)) r := by
    convert! ((((hasDerivAt_id r).const_mul (-(2 * K))).exp).mul (hd r hr).norm_sq) using 1
    simp [id_eq]
    ring
  have hsq : ‖w t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (show q t ≤ 0 by
      simpa [q, hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (show AntitoneOn q (Icc 0 T) by
            apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hq <;> intro r hr
            · exact (hqd r (by simpa [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
            · have hr' : r ∈ Ioo 0 T := by simpa [interior_Icc] using hr
              rw [(hqd r hr').deriv]
              apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
              have hi := (real_inner_le_norm (w r) (B r (w r))).trans
                (mul_le_mul_of_nonneg_left (((B r).le_opNorm (w r)).trans
                    (mul_le_mul_of_nonneg_right (hK _ (mem_image_of_mem B ⟨hr'.1.le, hr'.2.le⟩))
                      (norm_nonneg _)) : ‖B r (w r)‖ ≤ K * ‖w r‖) (norm_nonneg _))
              linarith) (⟨le_rfl, ht.1.trans ht.2⟩ : (0 : ℝ) ∈ Icc 0 T) ht ht.1) (exp_pos _)
  exact norm_eq_zero.1 (show ‖w t‖ = 0 by nlinarith [norm_nonneg (w t)])


/-- A field satisfying the stretching equation along a genuine trajectory
stays zero on that trajectory if it is initially zero. Coefficient
boundedness follows from continuity on the compact time interval. -/
theorem transport_eq_zero_along_trajectory
    (ω u : ℝ × E → E) X T
    (hω : ContinuousOn ω (Icc 0 T ×ˢ (univ : Set E)))
    (hX : ContinuousOn X (Icc 0 T))
    (hB : ContinuousOn (fun r => fderiv ℝ (fun x => u (r, x)) (X r)) (Icc 0 T))
    (hωdiff : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ ω (r, X r))
    (hmaterial : ∀ r ∈ Ioo 0 T,
      fderiv ℝ ω (r, X r) (1, u (r, X r)) =
        fderiv ℝ (fun x => u (r, x)) (X r) (ω (r, X r)))
    (hXderiv : ∀ r ∈ Ioo 0 T, HasDerivAt X (u (r, X r)) r)
    (hzero : ω (0, X 0) = 0) t (ht : t ∈ Icc 0 T) :
    ω (t, X t) = 0 := by
  apply linearODE_eq_zero (fun r => ω (r, X r))
    (fun r => fderiv ℝ (fun x => u (r, x)) (X r)) T
  · exact hω.comp (continuousOn_id.prodMk hX) (fun r hr => ⟨hr, mem_univ _⟩)
  · exact hB
  · intro r hr
    simpa [Function.comp_def, id_eq, hmaterial r hr] using ((hωdiff r hr).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hXderiv r hr)))
  · exact hzero
  · exact ht

end Euler.ComparatorBridge
