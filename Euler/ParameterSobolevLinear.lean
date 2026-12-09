module

public import Euler.ParameterSobolevBlocks
public import Init.Coe
public import Init.Core
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Fixed bounded maps preserve the actual fixed-Sobolev external word sums. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- The exact same external radius and fixed Sobolev order pass through
every fixed continuous linear map, with just its operator norm. -/
theorem block_comp_clm_le (directions : ι → P) q (L : E →L[ℝ] F)
    f (hf : ContDiff ℝ ∞ f) n x :
    block directions q (L ∘ f) n x ≤ ‖L‖*block directions q f n x := by
  unfold block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [(funext (wordDerivative_comp_clm directions L f hf w) : wordDerivative directions (L ∘ f) w = L ∘ wordDerivative directions f w)]
  exact (fun f hf ↦ show baseSize directions q (L ∘ f) x ≤ ‖L‖*baseSize directions q f x by
      unfold baseSize
      rw [mul_sum]
      exact sum_le_sum (fun k _ => wordSum_comp_clm_le directions L f hf k x)) _ (wordDerivative_contDiff directions f hf w)

theorem block_sub_le (directions : ι → P) q (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) n x :
    block directions q (f-g) n x ≤ block directions q f n x+block directions q g n x := by
  unfold block
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [(funext (wordDerivative_sub directions f g hf hg w) : wordDerivative directions (f-g) w =
      wordDerivative directions f w-wordDerivative directions g w)]
  exact baseSize_sub_le directions q _ _ (wordDerivative_contDiff directions f hf w)
    (wordDerivative_contDiff directions g hg w) x

end EulerParameterWordGevrey
