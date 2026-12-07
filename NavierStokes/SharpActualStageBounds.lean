module

public import NavierStokes.SharpGluedStageBounds
public import NavierStokes.ActualCandidateAssembly

@[expose] public section

noncomputable section

namespace NavierStokes.SharpActualStageBounds

open Set Function Filter ProblemStatement PhysicalWaveSum SharpGluedStageBounds
open CorrectionInitialization.ActualPrimary ActualCandidateAssembly
open scoped Topology ContDiff BigOperators

end NavierStokes.SharpActualStageBounds
