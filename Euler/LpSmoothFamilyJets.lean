module

public import Euler.LpSmoothFamily
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! All-order L² parameter regularity with the original square-integrable derivative bounds. -/

noncomputable section


namespace EulerLpSmoothFamily.SmoothFamily

open MeasureTheory Filter EulerLpDerivative
open scoped ContDiff Topology

universe u w

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type w}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contDiff_value_nat_aux (n : ℕ) :
    ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothFamily μ P V),
      ContDiff ℝ n A.value := by
  induction n with
  | zero =>
    intro V _ _ A
    exact contDiff_zero.2 (continuous_iff_continuousAt.2
      (fun a => (A.hasFDerivAt_value a).continuousAt))
  | succ n ih =>
    intro V _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a => (A.hasFDerivAt_value a).differentiableAt, by simp, ?_⟩
    rw [A.fderiv_value]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := Lp (P →L[ℝ] V) 2 μ) (F := P →L[ℝ] Lp V 2 μ)
      (derivativeBundling μ)).comp (ih (P →L[ℝ] V) A.derivative)

/-- Genuine smoothness in the full L² norm, not merely pointwise in the measured variable. -/
theorem contDiff_value (A : SmoothFamily μ P V) : ContDiff ℝ ∞ A.value := by simp [contDiff_infty, contDiff_value_nat_aux]

theorem norm_value_le (A : SmoothFamily μ P V) a : ‖A.value a‖ ≤ ‖A.bound 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [A.value_ae a, A.bounded 0] with x hx hb
  rw [hx]
  exact (show ‖A.field a x‖ ≤ A.bound 0 x by simpa [norm_iteratedFDeriv_zero] using hb a).trans (le_abs_self (A.bound 0 x))

private theorem norm_iteratedFDeriv_value_aux n :
    ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothFamily μ P V) (a : P),
      ‖iteratedFDeriv ℝ n A.value a‖ ≤ ‖A.bound n‖ := by
  induction n with
  | zero =>
    intro V _ _ A a
    rw [norm_iteratedFDeriv_zero]
    exact A.norm_value_le a
  | succ n ih =>
    intro V _ _ A a
    rw [← norm_iteratedFDeriv_fderiv, A.fderiv_value]
    have hi := ih (P →L[ℝ] V) A.derivative a
    rw [show A.derivative.bound n = A.bound (n+1) from rfl] at hi
    exact (ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := P)
        (F := Lp (P →L[ℝ] V) 2 μ) (G := P →L[ℝ] Lp V 2 μ)
        (derivativeBundling μ) (A.derivative.contDiff_value.contDiffAt (x := a)) (n := n) (by simp)).trans ((mul_le_mul_of_nonneg_right
      (derivativeBundling_norm_le_one (P := P) (V := V) μ) (norm_nonneg _)).trans
      (by simpa [one_mul] using hi))

end EulerLpSmoothFamily.SmoothFamily
