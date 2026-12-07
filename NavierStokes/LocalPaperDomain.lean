module

public import NavierStokes.LocalAngularGrowth

@[expose] public section

/-! # A common local domain for the paper's heat-exterior formula -/

noncomputable section

namespace NavierStokes.LocalPaperDomain

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology

end NavierStokes.LocalPaperDomain
