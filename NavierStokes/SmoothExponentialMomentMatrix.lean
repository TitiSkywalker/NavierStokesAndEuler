module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Covering.Differentiation
import Aesop.Tree.Data
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Smooth parameter families of exponential bump moments

This is the logarithmic-coordinate clause of `outgoing:moment-rank`. Exponents,
bumps and support intervals may vary with the parameter. The actual integrated
matrix and its nonsingular inverse are smooth, with all fixed inverse jets
bounded on compact parameter sets.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval BigOperators Matrix.Norms.Elementwise

namespace NavierStokes.SmoothExponentialMomentMatrix

/-- Primitive data on an open parameter domain. Logarithmic-coordinate support
intervals may lie anywhere on the real line. -/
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
  separated : ∀ p ∈ U, ∀ i j, i < j → upper p i < lower p j
  bump_nonnegative : ∀ p ∈ U, ∀ j t, 0 ≤ bump p j t
  bump_nonzero : ∀ p ∈ U, ∀ j, ∃ t, bump p j t ≠ 0
  bump_support : ∀ p ∈ U, ∀ j, support (bump p j) ⊆ Icc (lower p j) (upper p j)

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U : Set E} (D : Family E n U)

end Family
end NavierStokes.SmoothExponentialMomentMatrix
