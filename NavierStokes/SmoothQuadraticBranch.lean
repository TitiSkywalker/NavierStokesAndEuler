module
public import NavierStokes.SmoothMomentRepair
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Periodic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Smoothness of a continuous quadratic correction branch, including on
closed parameter sets. The implicit function theorem is applied in the
universal coefficient space, so no extension of the parameter data is needed. -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace NavierStokes.SmoothQuadraticBranch

variable {P D E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open SmoothMomentRepair

/-- The universal quadratic residual in coefficients, debt, and correction. -/
private def residual (z : RepairData E × E) : E :=
  z.1.1.1 z.2 + z.1.1.2 z.2 z.2 - z.1.2

end NavierStokes.SmoothQuadraticBranch
