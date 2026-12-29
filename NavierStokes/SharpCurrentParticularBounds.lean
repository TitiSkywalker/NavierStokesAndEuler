module
public import NavierStokes.SharpCurrentModeJets
public import NavierStokes.CurrentPhysicalRadialClosure
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.SharpCurrentParticularBounds

open Set Function Filter ProblemStatement CorrectionStep
open CorrectionInitialization ActualCurrentParticularBounds
open CorrectionInitialization.ActualPrimary (h outgoing nominal)
open LocalPhysicalCopyBounds SharpCurrentModeJets
open SharpCurrentPhysicalPhase (nativeMap fullMap smoothNear_comp weightedPhase_smoothNear nativeMap_smoothNear)
open scoped Topology ContDiff BigOperators

variable {B N0 : ℕ} {σ : ℝ} {x : CycleState (ActualInitialization.Index B N0)}

private theorem commonGap_bound (n : ℕ) :
    CurrentPhysicalModeGerms.commonGap n ≤ CommonWindow.gap h := by
  have hn := CommonWindow.native_le_index_add h outgoing.data.h_pos.le n
  unfold CurrentPhysicalModeGerms.commonGap
  omega

end NavierStokes.SharpCurrentParticularBounds
