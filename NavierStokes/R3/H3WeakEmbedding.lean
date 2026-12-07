module

public import NavierStokes.R3.H3Approximation
public import NavierStokes.R3.H3Embedding
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! # Sobolev embedding for genuine weak H³ fields

The estimate is passed through a smooth compact approximation in L² of all
weak jets. No classical derivatives of the limiting field are used.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace NavierStokesR3.H3Embedding
open scoped ContDiff Topology InnerProductSpace BigOperators

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

theorem squareEnergy_eq_norm_toLp {f : Space → Space} (hf : MemLp f 2 volume) :
    squareEnergy f = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end NavierStokesR3.H3Embedding
