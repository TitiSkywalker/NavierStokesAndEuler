module
public import NavierStokes.R3.H3Definitions
import Mathlib.MeasureTheory.Group.Integral
import NavierStokes.PeriodicSobolev
import NavierStokes.R3.ProblemStatement
import NavierStokes.R3.H3Approximation
import Std.Time.DateTime.Timestamp
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.L2Space
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Sobolev embedding for genuine weak H³ fields

The estimate is passed through a smooth compact approximation in L² of all
weak jets. No classical derivatives of the limiting field are used.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

theorem squareEnergy_eq_norm_toLp {f : Space → Space} (hf : MemLp f 2 volume) :
    squareEnergy f = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end NavierStokesR3.H3Embedding
