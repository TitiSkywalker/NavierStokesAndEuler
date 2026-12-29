module
public import NavierStokes.LocalAngularGrowth
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # A common local domain for the paper's heat-exterior formula -/

noncomputable section

namespace NavierStokes.LocalPaperDomain

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology

end NavierStokes.LocalPaperDomain
