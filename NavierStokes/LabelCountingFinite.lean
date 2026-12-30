module
public import NavierStokes.SlotColoring
public import Mathlib.Tactic.Positivity
public import NavierStokes.SlotGeometry
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.LabelCountingFinite

open SlotColoring
open scoped BigOperators

end NavierStokes.LabelCountingFinite
