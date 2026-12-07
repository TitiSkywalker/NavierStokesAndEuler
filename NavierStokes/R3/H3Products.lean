module

public import NavierStokes.R3.H3Comparison

@[expose] public section

/-! # L² product limits used in Sobolev energy comparison -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.H3Comparison
open scoped Topology ContDiff

open NavierStokes.ProblemStatement

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

end NavierStokesR3.H3Comparison
