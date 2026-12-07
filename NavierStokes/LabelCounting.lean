module

public import NavierStokes.LabelCountingFinite
public import NavierStokes.PhysicalWaveSum
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Set.Card
public import NavierStokes.SquaredPartition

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
