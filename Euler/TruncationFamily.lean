module

public import Euler.SmoothTimeField
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SizeOf
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Concrete data required of compact solenoidal velocity truncations.
The actual radial-potential construction supplies this record separately. -/
noncomputable section

open Set MeasureTheory EulerSmoothLimit
open scoped ContDiff

namespace Euler.ComparatorBridge
open scoped ContDiff

/-- A family of smooth bounded truncations on a fixed unit time interval,
with uniform kinetic energy and agreement inside the prescribed radius. -/
structure FiniteEnergyTruncationFamily (v : Space → ℝ → Space) where
  coefficient : ℝ → SmoothTimeField (Icc (0 : ℝ) 1) Space Space
  energy : ℝ
  divergence : ∀ R, 0 < R → ∀ t x,
    EulerSmoothLimit.divergence ((coefficient R).field t : Space → Space) x = 0
  memLp : ∀ R, 0 < R → ∀ t, MemLp ((coefficient R).field t : Space → Space) 2 volume
  energy_bound : ∀ R, 0 < R → ∀ t,
    (∫ x, ‖(coefficient R).field t x‖ ^ 2) ≤ energy
  agrees : ∀ R, 0 < R → ∀ t : Icc (0 : ℝ) 1, ∀ x, ‖x‖ < R →
    (coefficient R).field t x = v x t

end Euler.ComparatorBridge
