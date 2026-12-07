module

public import NavierStokes.SmoothMomentRepair
public import Aesop.BuiltinRules
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-! Smoothness of a continuous quadratic correction branch, including on
closed parameter sets. The implicit function theorem is applied in the
universal coefficient space, so no extension of the parameter data is needed. -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace NavierStokes.SmoothQuadraticBranch
open scoped Topology ContDiff

variable {P D E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open SmoothMomentRepair

/-- The universal quadratic residual in coefficients, debt, and correction. -/
private def residual (z : RepairData E × E) : E :=
  z.1.1.1 z.2 + z.1.1.2 z.2 z.2 - z.1.2

end NavierStokes.SmoothQuadraticBranch
