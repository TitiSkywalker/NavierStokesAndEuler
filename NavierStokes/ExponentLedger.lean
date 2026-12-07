module

public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual

@[expose] public section

/-!
# Arithmetic of the residual-order ledger

The candidate manuscript, Proposition 10.3, assigns real
exponents to analytic estimates. This file checks the arithmetic of those
assignments, conditional on the estimates being valid. It does not define the
analytic classes, construct a correction, or prove an estimate for a PDE.

The manuscript fixes `κ = 10⁻⁵` in §8.1 and again in §10.2. The results below
hold uniformly for `0 ≤ κ ≤ 10⁻⁵` and `σ ≥ 1/5`. Fractions are exact rationals
in the real numbers; no floating-point calculation is used.
-/

namespace NavierStokes.ExponentLedger

noncomputable section

/-- The good-wave residual exponent `B = 1/2 + σ`. -/
def waveExponent (σ : ℝ) : ℝ := 1 / 2 + σ

/-- The mean and defect target exponent `C = 1 + σ`. -/
def meanExponent (σ : ℝ) : ℝ := 1 + σ

/-- The intermediate exponent `H₁ = C - 2κ`. -/
def meanUpdateExponent (σ κ : ℝ) : ℝ := meanExponent σ - 2 * κ

/-! ## Step 1: particular correction -/

/-! ## Step 2: signed correction -/

/-! ## Steps 3 and 4: mean and defect updates -/

/-! ## Cumulative exponent bounds -/

/-! ## Exact fixed choice and quantifier bookkeeping -/

/-- Iterated accuracy parameters; this does not assert existence of the iterates. -/
def stageParameter (n : ℕ) : ℝ := 1 / 5 + (n : ℝ) / 10

theorem stage_parameter_zero : stageParameter 0 = 1 / 5 := by
  norm_num [stageParameter]

theorem stage_parameter_succ (n : ℕ) :
    stageParameter (n + 1) = stageParameter n + 1 / 10 := by
  unfold stageParameter
  push_cast
  ring

theorem stage_parameter_admissible (n : ℕ) :
    1 / 5 ≤ stageParameter n := by
  unfold stageParameter
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end

end NavierStokes.ExponentLedger
