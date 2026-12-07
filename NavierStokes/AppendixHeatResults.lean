module

public import NavierStokes.HeatProfileExtension

@[expose] public section

/-! Exact endpoint jets and quantitative small-argument estimates for the
gamma integral in `heat:exterior`. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokes.AppendixHeatResults
open scoped Topology ContDiff

open RadialHeatProfile

end NavierStokes.AppendixHeatResults
