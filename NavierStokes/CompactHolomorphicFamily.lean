module
public import NavierStokes.HolomorphicFamily
public import Mathlib.Analysis.Complex.Liouville
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.CompactHolomorphicFamily

open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval NNReal

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end NavierStokes.CompactHolomorphicFamily
