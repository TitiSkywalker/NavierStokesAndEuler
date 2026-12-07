module

public import NavierStokes.SharpCurrentPhysicalPhase
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Notation
public import Init.Prelude

@[expose] public section

noncomputable section
namespace NavierStokes.SharpCurrentModeJets
open Set Function Filter ProblemStatement CorrectionInitialization
open LocalPhysicalCopyBounds SharpCurrentPhysicalPhase
open scoped ContDiff Topology

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

end NavierStokes.SharpCurrentModeJets
