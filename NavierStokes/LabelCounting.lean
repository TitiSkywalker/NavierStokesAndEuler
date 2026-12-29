module
public import NavierStokes.SquaredPartition
public import NavierStokes.LabelCountingFinite
public import NavierStokes.PhysicalWaveSum
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Quantitative counts of slow-grid labels

The boxes here use the actual normalized spacing `S_n⁻³` and the actual
`SlotColoring.Label` indices. The radius factor is arbitrary and fixed, so
the counting bounds include every fixed-factor enlargement.
-/

noncomputable section

namespace NavierStokes.LabelCounting

open Set
open scoped BigOperators
open SlotColoring SquaredPartition

end NavierStokes.LabelCounting
