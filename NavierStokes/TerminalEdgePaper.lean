module
public import NavierStokes.TerminalEdgeFactor
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The lower weighted estimate for the actual terminal stress. -/

noncomputable section

open Set

namespace NavierStokes.TerminalEdgePaper

open TerminalEdgeFactor OutgoingTail

end NavierStokes.TerminalEdgePaper
