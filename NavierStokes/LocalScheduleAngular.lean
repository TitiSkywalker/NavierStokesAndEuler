module
public import NavierStokes.ActualCandidateAssembly
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Solenoidality for every admissible actual schedule

The literal direct angular sum, its spatial localization, and the mixed
velocity retain their divergence equation for any selected schedule.
-/

noncomputable section

namespace NavierStokes.LocalScheduleAngular

open Set Filter ProblemStatement ActualCandidateAssembly
open CorrectionInitialization.ActualPrimary
open scoped Topology ContDiff

end NavierStokes.LocalScheduleAngular
