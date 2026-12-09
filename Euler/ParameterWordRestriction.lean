module

public import Euler.ParameterSobolevCoefficient
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Exact parameter restriction and injective subalphabet bounds for genuine derivative words. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P Q E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]

/-- Restricting parameters does not change a fixed block when the directions are transported. -/
theorem block_comp_right (directions : ι → P) (A : P →L[ℝ] Q)
    q (f : Q → E) (hf : ContDiff ℝ ∞ f) n x :
    block directions q (f ∘ A) n x = block (A ∘ directions) q f n (A x) := by
  rw [block_eq_sum_levels _ q _ (hf.comp A.contDiff),block_eq_sum_levels _ q _ hf]
  exact sum_congr rfl (fun k _ => (fun n ↦ show wordSum directions (f ∘ A) n x = wordSum (A ∘ directions) f n (A x) by
      unfold wordSum
      exact sum_congr rfl (fun w _ => congrArg norm ((fun directions (A : P →L[ℝ] Q)
          f (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) x ↦ show wordDerivative directions (f ∘ A) w x = wordDerivative (A ∘ directions) f w (A x) by
          exact (congrArg (fun D => D (fun j => directions (w j)))
              (A.iteratedFDeriv_comp_right hf x (i := n) (by simp)))) directions A f hf w x))) (n+k))

end EulerParameterWordGevrey
