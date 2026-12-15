module
public import Euler.ParameterWordGevrey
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

/-! Smoothness and exact concatenation of genuine directional word derivatives. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wordDerivative_contDiff (directions : ι → P) (f : P → E)
    (hf : ContDiff ℝ ∞ f) {n : ℕ} (w : Fin n → ι) :
    ContDiff ℝ ∞ (wordDerivative directions f w) := by
  induction n generalizing f with
  | zero =>
    have he : wordDerivative directions f w = f := funext (wordDerivative_zero directions f w)
    rwa [he]
  | succ n ih =>
    have he : wordDerivative directions f w =
        wordDerivative directions (directional directions f (w (Fin.last n))) (Fin.init w) := by
      funext x
      simpa only [Fin.snoc_init_self] using
        wordDerivative_snoc directions f hf (Fin.init w) (w (Fin.last n)) x
    rw [he]
    exact ih _ (directional_contDiff directions f hf (w (Fin.last n))) (Fin.init w)

/-- The sum over all words can be decomposed for any scalar expression on words. -/
theorem sum_words_snoc [Fintype ι] (n : ℕ) (a : (Fin (n+1) → ι) → ℝ) :
    (∑ w, a w) = ∑ i, ∑ w : Fin n → ι, a (Fin.snoc w i) := by
  calc
    _ = ∑ z : ι × (Fin n → ι), a (Fin.snoc z.2 z.1) :=
      ((Fin.snocEquiv (fun _ : Fin (n+1) => ι)).sum_comp a).symm
    _ = _ := Fintype.sum_prod_type _

end EulerParameterWordGevrey
