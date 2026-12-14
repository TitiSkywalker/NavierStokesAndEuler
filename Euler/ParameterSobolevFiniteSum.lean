module
public import Euler.ParameterSobolevScaling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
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

/-! Finite sums preserve genuine fixed-Sobolev external-word estimates. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem block_finset_sum_le (directions : ι → P) (q : ℕ) (s : Finset κ) (f : κ → P → E)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (n : ℕ) (x : P) :
    block directions q (∑ k ∈ s, f k) n x ≤ ∑ k ∈ s, block directions q (f k) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change block directions q (fun _ : P => (0 : E)) n x ≤ 0
    rw [block_zero_function]
  | @insert k s hks ih =>
    rw [sum_insert hks, sum_insert hks]
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      have he : (∑ j ∈ s, f j) = fun y => ∑ j ∈ s, f j y := by
        funext y
        exact Finset.sum_apply y s f
      rw [he]
      exact ContDiff.sum (fun j hj => hf j (mem_insert_of_mem hj))
    exact (block_add_le directions q (f k) (∑ j ∈ s, f j)
      (hf k (mem_insert_self k s)) hs n x).trans
      (add_le_add (le_refl _) (ih (fun j hj => hf j (mem_insert_of_mem hj))))

end EulerParameterWordGevrey
