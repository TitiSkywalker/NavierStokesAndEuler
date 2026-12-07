module

public import NavierStokes.HolomorphicFamily

@[expose] public section

noncomputable section

namespace NavierStokes.CompactHolomorphicFamily

open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval NNReal

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end NavierStokes.CompactHolomorphicFamily
