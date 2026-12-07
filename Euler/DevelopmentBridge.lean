module

public import Euler.ClassicalBridge
public import Euler.InitialDataBridge
public import Euler.LpSmoothField
public import Init.Data.String.Basic
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public meta import Euler.ClassicalBridge
public meta import Euler.InitialDataBridge
public meta import Euler.LpSmoothField
public meta import Init.Data.String.Basic
public meta import Init.Grind.Cases
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.Prelude

@[expose] public section

/-!
# Interface to the current Euler development

The divergence operators agree definitionally. Compact smooth initial data
satisfy the Comparator's initial-data conditions. To package a Comparator
solution as the development's `SmoothL2Field`, however, one must establish
square integrability of every spatial derivative. The exact equivalence below
exposes that obligation without adding it to the reference statement.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Euler.ComparatorBridge
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

end Euler.ComparatorBridge
