module

public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.Widget.Calc

@[expose] public section

/-!
# Tangent projection and pressure cancellation

This file checks the algebra in manuscript Lemma 8.4, equation (27), and
Appendix A.3.  The vectors are in an arbitrary real inner-product space;
`Kt` denotes the value of the matrix `K` on `t`.  No assertion about the
existence, size, or differentiated estimates of a pulse is made here.
-/

namespace NavierStokes.TangentProjection

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped InnerProductSpace

/-- Orthogonal projection onto the hyperplane perpendicular to `n`, for `n ≠ 0`. -/
def tangentProj (n f : E) : E := f - (⟪n, f⟫_ℝ / ⟪n, n⟫_ℝ) • n

/-- The right-hand side of equation (27), with the viscous coefficient `δ`. -/
def projectedRhs (n n' t Kt f : E) (δ : ℝ) : E :=
  -Kt + ((⟪n, Kt⟫_ℝ - ⟪n', t⟫_ℝ) / ⟪n, n⟫_ℝ) • n - δ • t - tangentProj n f

/-- The real coefficient of the normal vector canceled by pressure. -/
def pressureCoefficient (n n' t Kt f : E) : ℝ :=
  (⟪n, Kt⟫_ℝ - ⟪n', t⟫_ℝ + ⟪n, f⟫_ℝ) / ⟪n, n⟫_ℝ

theorem tangentProj_normal {n : E} (hn : n ≠ 0) (f : E) :
    ⟪n, tangentProj n f⟫_ℝ = 0 := by
  have hn2 : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hn
  simp only [tangentProj, inner_sub_right, inner_smul_right]
  rw [div_mul_cancel₀ _ hn2, sub_self]

/-- The full normal identity includes the damping of an existing tangency defect. -/
theorem normal_projectedRhs {n : E} (hn : n ≠ 0) (n' t Kt f : E) (δ : ℝ) :
    ⟪n, projectedRhs n n' t Kt f δ⟫_ℝ = -⟪n', t⟫_ℝ - δ * ⟪n, t⟫_ℝ := by
  have hn2 : ⟪n, n⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hn
  simp only [projectedRhs, inner_sub_right, inner_add_right, inner_neg_right,
    inner_smul_right, tangentProj_normal hn, div_mul_cancel₀ _ hn2]
  ring

/-- In particular the projected vector field has the normal derivative required by tangency. -/
theorem normal_projectedRhs_of_tangent {n : E} (hn : n ≠ 0)
    (n' t Kt f : E) (δ : ℝ) (ht : ⟪n, t⟫_ℝ = 0) :
    ⟪n, projectedRhs n n' t Kt f δ⟫_ℝ = -⟪n', t⟫_ℝ := by
  rw [normal_projectedRhs hn, ht]
  ring

/-- Rearranging the projected equation leaves exactly this normal vector. -/
theorem projected_balance (n n' t Kt f : E) (δ : ℝ) :
    projectedRhs n n' t Kt f δ + Kt + δ • t + f =
      pressureCoefficient n n' t Kt f • n := by
  unfold projectedRhs tangentProj pressureCoefficient
  module

/-- A pressure force with the opposite normal coefficient cancels the residual exactly. -/
theorem pressure_cancellation (n n' t Kt f : E) (δ : ℝ) :
    projectedRhs n n' t Kt f δ + Kt + δ • t -
      pressureCoefficient n n' t Kt f • n = -f := by
  have h := projected_balance n n' t Kt f δ
  rw [← h]
  abel

/-- With `c = k j' ≠ 0`, the manuscript's pressure is `i A / c`.
Multiplication by the Fourier gradient `i c` yields `-A`, fixing the sign. -/
theorem complex_pressure_sign (A c : ℂ) (hc : c ≠ 0) :
    (Complex.I * c) * (Complex.I * A / c) = -A := by
  calc
    (Complex.I * c) * (Complex.I * A / c) =
        (Complex.I * Complex.I) * A * (c / c) := by ring
    _ = -A := by rw [Complex.I_mul_I, div_self hc]; ring

end

end NavierStokes.TangentProjection
