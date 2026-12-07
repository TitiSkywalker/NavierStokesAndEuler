module

public import NavierStokes.R3CompactCandidate
public import NavierStokes.ActualCandidateAssembly

@[expose] public section

/-!
# The project's actual sums give a compact whole-space candidate

This is an extraction from `selected_witness`, which retains the original
potential, direct field, and pressure sums. It does not invoke whole-space
uniqueness or claim the comparator's nonexistence conclusion.
-/

noncomputable section

namespace NavierStokes.R3CompactCandidate

open ProblemStatement

end NavierStokes.R3CompactCandidate
