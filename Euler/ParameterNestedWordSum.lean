module
public import Euler.ParameterWordHigher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Euler.ParameterWordGevrey
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The finite sum of nested genuine derivative words is the corresponding longer word sum. -/

noncomputable section

namespace EulerParameterWordGevrey

open Finset
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem sum_wordSum_wordDerivative (directions : ι → P) (f : P → E)
    (hf : ContDiff ℝ ∞ f) (k n : ℕ) (x : P) :
    (∑ w : Fin k → ι, wordSum directions (wordDerivative directions f w) n x) =
      wordSum directions f (k+n) x := by
  induction k generalizing f with
  | zero =>
    have he (w : Fin 0 → ι) : wordDerivative directions f w = f :=
      funext (wordDerivative_zero directions f w)
    simp only [he, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      one_smul, Nat.zero_add]
  | succ k ih =>
    rw [sum_words_snoc]
    have he (i : ι) (w : Fin k → ι) :
        wordDerivative directions f (Fin.snoc w i) =
          wordDerivative directions (directional directions f i) w :=
      funext (wordDerivative_snoc directions f hf w i)
    simp_rw [he, ih _ (directional_contDiff directions f hf _)]
    simpa only [show k+1+n=k+n+1 by omega] using (wordSum_succ directions f hf (k+n) x).symm

end EulerParameterWordGevrey
