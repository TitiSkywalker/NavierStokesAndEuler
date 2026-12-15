module
public import Euler.ParameterSobolevBlocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Fixed bounded maps preserve the actual fixed-Sobolev external word sums. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem baseSize_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (x : P) :
    baseSize directions q (L ∘ f) x ≤ ‖L‖*baseSize directions q f x := by
  unfold baseSize
  rw [mul_sum]
  exact sum_le_sum (fun k _ => wordSum_comp_clm_le directions L f hf k x)

/-- The exact same external radius and fixed Sobolev order pass through
every fixed continuous linear map, with just its operator norm. -/
theorem block_comp_clm_le (directions : ι → P) (q : ℕ) (L : E →L[ℝ] F)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (L ∘ f) n x ≤ ‖L‖*block directions q f n x := by
  unfold block
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (L ∘ f) w = L ∘ wordDerivative directions f w :=
    funext (wordDerivative_comp_clm directions L f hf w)
  rw [he]
  exact baseSize_comp_clm_le directions q L _ (wordDerivative_contDiff directions f hf w) x

theorem block_sub_le (directions : ι → P) (q : ℕ) (f g : P → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : P) :
    block directions q (f-g) n x ≤ block directions q f n x+block directions q g n x := by
  unfold block
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have he : wordDerivative directions (f-g) w =
      wordDerivative directions f w-wordDerivative directions g w :=
    funext (wordDerivative_sub directions f g hf hg w)
  rw [he]
  exact baseSize_sub_le directions q _ _ (wordDerivative_contDiff directions f hf w)
    (wordDerivative_contDiff directions g hg w) x

end EulerParameterWordGevrey
