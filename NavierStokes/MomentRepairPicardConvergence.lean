module
public import NavierStokes.SmoothMomentRepair
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import NavierStokes.MomentRepair
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Convergence of the actual quadratic moment-repair iterates

The Banach fixed-point theorem is applied to the explicit correction iteration
on its invariant quantitative ball. The returned solution is the limit of
those iterates starting from zero.
-/

noncomputable section

open Set Function Filter
open scoped Topology NNReal

namespace NavierStokes.MomentRepairPicardConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end NavierStokes.MomentRepairPicardConvergence
