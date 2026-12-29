module
public import NavierStokes.ActualCandidateAssembly
public import NavierStokes.R3.ActualCandidate
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Endpoint extensions for every admissible diagonal schedule

All statements retain the supplied schedule. This allows the local paper
construction to select a schedule with extra quantitative residual bounds
without losing the endpoint extension and global candidate conclusions.
-/

noncomputable section

namespace NavierStokes.LocalScheduleWitness

open Set Filter ProblemStatement ActualCandidateAssembly
open CorrectionInitialization.ActualPrimary
open JointResidualLimits (OneSidedExtension AwayExtensions)
open scoped Topology ContDiff

end NavierStokes.LocalScheduleWitness
