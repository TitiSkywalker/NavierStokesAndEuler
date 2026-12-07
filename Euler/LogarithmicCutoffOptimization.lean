module

public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual

@[expose] public section

/-! Optimization of the actual heat-scale estimate used in the
whole-space logarithmic gradient bound. -/

noncomputable section

namespace EulerLogarithmicCutoff

open Real

theorem optimize (X c L W H : ℝ) (hc : 0 ≤ c) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      X ≤ c*(L+W*(-log ε)+ε^(1/4 : ℝ)*H)) :
    X ≤ 4*c*(1+L+W*log (exp 1+H)) := by
  let A := exp 1+H
  have hE : 1 < exp (1 : ℝ) := by
    simpa only [exp_zero] using exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1)
  have hA1 : 1 < A := by dsimp [A]; linarith
  have hA0 : 0 < A := zero_lt_one.trans hA1
  have hl : 0 < log A := log_pos hA1
  let ε := exp (-4*log A)
  have he0 : 0 < ε := exp_pos _
  have he1 : ε < 1 := by
    have hneg : -4*log A < 0 := by linarith
    simpa only [exp_zero] using exp_lt_exp.mpr hneg
  have heLog : -log ε=4*log A := by simp only [ε,log_exp]; ring
  have hePow : ε^(1/4 : ℝ)=A⁻¹ := by
    dsimp [ε]
    rw [rpow_def_of_pos (exp_pos _),log_exp,
      show (-4*log A)*(1/4 : ℝ) = -log A by ring,exp_neg,exp_log hA0]
  have hHA : H ≤ A := le_add_of_nonneg_left (exp_pos 1).le
  have hsmall : A⁻¹*H ≤ 1 := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one hA0).mpr hHA
  have h := hbound ε he0 he1
  rw [heLog,hePow] at h
  have hmid : X ≤ c*(L+4*(W*log A)+1) := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hc
    linarith only [hsmall]
  have hdiff : 0 ≤ c*(3+3*L) := mul_nonneg hc (by linarith)
  change X ≤ 4*c*(1+L+W*log A)
  linarith only [hmid,hdiff]

end EulerLogarithmicCutoff
