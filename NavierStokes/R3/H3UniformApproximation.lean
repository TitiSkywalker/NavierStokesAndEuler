module

public import NavierStokes.R3.H3Operations
public import NavierStokes.R3.H3WeakEmbedding

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Embedding
open scoped ContDiff Topology BigOperators

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

end NavierStokesR3.H3Embedding
