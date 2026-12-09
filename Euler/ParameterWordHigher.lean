module

public import Euler.ParameterWordGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
open Fin

@[expose] public section

/-! Smoothness and exact concatenation of genuine directional word derivatives. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem wordDerivative_contDiff directions (f : P → E)
    (hf : ContDiff ℝ ∞ f) {n} (w : Fin n → ι) :
    ContDiff ℝ ∞ (wordDerivative directions f w) := by
  induction n generalizing f with
  | zero =>
    rwa [(funext (wordDerivative_zero directions f w) : wordDerivative directions f w = f)]
  | succ n ih =>
    rw [(show wordDerivative directions f w =
        wordDerivative directions (directional directions f (w (last n))) (init w) by
        funext x
        simpa [snoc_init_self] using
          wordDerivative_snoc directions f hf (init w) (w (last n)) x)]
    exact ih _ (directional_contDiff directions f hf (w (last n))) (init w)

/-- The sum over all words can be decomposed for any scalar expression on words. -/
theorem sum_words_snoc [Fintype ι] n (a : (Fin (n+1) → ι) → ℝ) :
    (∑ w, a w) = ∑ i, ∑ w, a (snoc w i) := by
  calc
    _ = ∑ z, a (snoc z.2 z.1) :=
      ((snocEquiv (fun _ => ι)).sum_comp a).symm
    _ = _ := Fintype.sum_prod_type _

end EulerParameterWordGevrey
