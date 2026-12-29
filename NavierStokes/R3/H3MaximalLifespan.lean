module
public import NavierStokes.R3.H3CandidateStrong
public import NavierStokes.R3.H3CandidateUniqueness
public import NavierStokes.R3.H3Blowup
public import NavierStokes.R3.Theorem
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Exact maximal classical H³ lifespan on ℝ³

The solution class uses genuine weak H³ jets with their L² topology, actual
L² time differentiation, and the same forcing and initial velocity. No
periodicity or pressure normalization is imposed on competing solutions.
-/

noncomputable section

open Set

namespace NavierStokesR3.H3Comparison

open ProblemStatement H3Embedding

end NavierStokesR3.H3Comparison
