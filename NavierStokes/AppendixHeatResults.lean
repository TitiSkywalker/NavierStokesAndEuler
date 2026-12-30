module
public import NavierStokes.HeatProfileExtension
public import Mathlib.Analysis.Calculus.SmoothSeries
public import NavierStokes.SmoothParameterIntegral
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Exact endpoint jets and quantitative small-argument estimates for the
gamma integral in `heat:exterior`. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.AppendixHeatResults

open RadialHeatProfile

end NavierStokes.AppendixHeatResults
