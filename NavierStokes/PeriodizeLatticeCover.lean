module

public import NavierStokes.PeriodicLocalization
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# A nearest integer lattice point

Every spatial point lies in a translate of the closed fundamental cube.
-/

noncomputable section

namespace NavierStokes.PeriodicLocalization

open ProblemStatement

/-- Rounding each coordinate places a point in the closed fundamental cube. -/
theorem exists_lattice_near (x : Space) :
    ∃ n : Lattice, ∀ i : Fin 3, |(x - lattice n) i| ≤ 1 / 2 := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, ?_⟩
  intro i
  change |x i - (⌊x i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  have hlo := Int.floor_le (x i + 1 / 2)
  have hhi := Int.lt_floor_add_one (x i + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

end NavierStokes.PeriodicLocalization
