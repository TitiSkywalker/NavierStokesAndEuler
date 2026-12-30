module
public import NavierStokes.R3.H3WeakEmbedding
public import NavierStokes.R3.H3Operations
public import NavierStokes.R3.H3Embedding
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

end NavierStokesR3.H3Embedding
