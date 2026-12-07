module

public import NavierStokes.WholeDomainStageBounds
public import NavierStokes.ActualCandidateAssembly
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

noncomputable section

namespace NavierStokes.WholeDomainStageBounds

open Set Function Filter ProblemStatement CorrectionInitialization
open CorrectionInitialization.ActualPrimary ActualCandidateAssembly PhysicalWaveSum
open scoped Topology ContDiff BigOperators

/-- One common scale for every finite stage and every derivative order. -/
noncomputable def commonQ (B N0 : ℕ) : ℝ :=
  ChartScales.Q (ActualCandidateConstruction.residualBand B N0)

theorem commonQ_pos (B N0 : ℕ) : 0 < commonQ B N0 := ChartScales.Q_pos _

theorem commonQ_lt_original (B N0 : ℕ) : commonQ B N0 < ActualCandidateConstruction.qbig B N0 := by
  have he := ActualCandidateConstruction.twice_residual_scale B N0
  have hp := commonQ_pos B N0
  change 2 * commonQ B N0 = _ at he
  linarith

end NavierStokes.WholeDomainStageBounds
