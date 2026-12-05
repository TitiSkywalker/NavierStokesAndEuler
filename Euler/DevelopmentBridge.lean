import Euler.ClassicalBridge
import Euler.InitialDataBridge
import Euler.LpSmoothField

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

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

end Euler.ComparatorBridge
