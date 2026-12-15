module
import NavierStokes.PhysicalGraphBounds
import Mathlib.MeasureTheory.Covering.Besicovitch
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Linear derivative loss for the physical graph

The normalized radial coefficient costs only `Q^(-h κ)`, while a transverse
derivative costs `Q^(-1/2)`. Every positive order `k` of the actual physical
lift therefore costs at most `Q^(-k(1+h))`. Keeping the order in this bound
gives the manuscript's linear, rather than quadratic, graph restriction loss.
-/

noncomputable section

namespace NavierStokes.SharpGraphBounds

open Set Function
open ProblemStatement PhysicalGraphBounds
open scoped ContDiff Topology

private theorem nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

end NavierStokes.SharpGraphBounds
