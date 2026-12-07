module

public import NavierStokes.SharpPhysicalLogBounds
public import NavierStokes.WholeDomainActualStageBounds
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

noncomputable section

namespace NavierStokes.WholeDomainStageBounds

open Set Function Filter ProblemStatement PhysicalWaveSum SharpGluedStageBounds
open CorrectionInitialization.ActualPrimary ActualCandidateAssembly
open scoped Topology ContDiff BigOperators

noncomputable abbrev seedT (B N0 : ℕ) :=
  ActualPhysicalStageBounds.actualInitialTemporalInput B N0 (ActualCandidateConstruction.firstBand B N0)
    (ActualCandidateConstruction.firstBand_four B N0)
noncomputable abbrev seedR (B N0 : ℕ) :=
  ActualPhysicalStageBounds.actualInitialRankInput B N0 (ActualCandidateConstruction.firstBand B N0)
    (ActualCandidateConstruction.firstBand_four B N0)
noncomputable abbrev seedB (B N0 : ℕ) :=
  ActualPhysicalStageBounds.actualInitialAngularInput B N0 (ActualCandidateConstruction.firstBand B N0)
    (ActualCandidateConstruction.firstBand_four B N0)
noncomputable abbrev seedP (B N0 : ℕ) :=
  ActualPhysicalStageBounds.actualInitialPressureInput B N0 (ActualCandidateConstruction.firstBand B N0)
    (ActualCandidateConstruction.firstBand_four B N0)

end NavierStokes.WholeDomainStageBounds
