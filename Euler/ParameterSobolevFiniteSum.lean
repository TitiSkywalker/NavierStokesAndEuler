module

public import Euler.ParameterSobolevCoefficient
public import Euler.ParameterSobolevScaling
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Finite sums preserve genuine fixed-Sobolev external-word estimates. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem block_finset_sum_le (directions : ι → P) q s (f : κ → P → E)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) n x :
    block directions q (∑ k ∈ s, f k) n x ≤ ∑ k ∈ s, block directions q (f k) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [sum_empty]
    change block directions q (fun _ => (0 : E)) n x ≤ 0
    rw [block_zero_function]
  | @insert k s hks ih =>
    rw [sum_insert hks, sum_insert hks]
    exact (block_add_le directions q (f k) (∑ j ∈ s, f j)
      (hf k (mem_insert_self k s)) (show ContDiff ℝ ∞ (∑ j ∈ s, f j) by
          rw [(show (∑ j ∈ s, f j) = fun y => ∑ j ∈ s, f j y by
              funext y
              exact Finset.sum_apply y s f)]
          exact ContDiff.sum (fun j hj => hf j (mem_insert_of_mem hj))) n x).trans
      (add_le_add (le_refl _) (ih (fun j hj => hf j (mem_insert_of_mem hj))))

end EulerParameterWordGevrey
