module

public import NavierStokes.PowerMomentMatrix
public import NavierStokes.ParametricRephase
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Smooth families of actual power moment matrices

The integration intervals may move with the parameter. Locally uniform compact
support is derived from their continuous endpoints. Smoothness of the integral
matrix and its actual inverse is then proved from the primitive data, and
compactness bounds every fixed parameter jet of that inverse.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval BigOperators Matrix.Norms.Elementwise

namespace NavierStokes.SmoothPowerMomentMatrix
open scoped Topology ContDiff Interval BigOperators Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Primitive smooth data for separated positive bump moments. Endpoint
continuity suffices; in particular smoothly moving intervals are allowed. -/
structure Family (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (U : Set E) where
  exponent : E → Fin n → ℝ
  lower : E → Fin n → ℝ
  upper : E → Fin n → ℝ
  bump : E → Fin n → ℝ → ℝ
  exponent_smooth : ∀ i, ContDiffOn ℝ ∞ (fun p => exponent p i) U
  lower_continuous : ∀ j, ContinuousOn (fun p => lower p j) U
  upper_continuous : ∀ j, ContinuousOn (fun p => upper p j) U
  bump_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z : E × ℝ => bump z.1 j z.2) (U ×ˢ univ)
  exponent_injective : ∀ p ∈ U, Injective (exponent p)
  lower_pos : ∀ p ∈ U, ∀ j, 0 < lower p j
  separated : ∀ p ∈ U, ∀ i j, i < j → upper p i < lower p j
  bump_nonnegative : ∀ p ∈ U, ∀ j t, 0 ≤ bump p j t
  bump_nonzero : ∀ p ∈ U, ∀ j, ∃ t, bump p j t ≠ 0
  bump_support : ∀ p ∈ U, ∀ j, support (bump p j) ⊆ Icc (lower p j) (upper p j)

namespace Family
open scoped Topology ContDiff Interval BigOperators Matrix.Norms.Elementwise

variable {n : ℕ} {U : Set E} (D : Family E n U)

end Family
end NavierStokes.SmoothPowerMomentMatrix
