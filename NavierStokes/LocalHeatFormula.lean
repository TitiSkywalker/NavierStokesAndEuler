module
public import NavierStokes.LocalHeatPressure
public import NavierStokes.DirectAngularDiagonal
public import NavierStokes.LocalRankDefect
public import NavierStokes.OffplaneCorrectionExtensions
public import NavierStokes.TimeLocalization
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The literal exterior heat profile in radial coordinates

This packages the existing heat solution using the manuscript's argument
`τ / r²`, with its fixed normalization absorbed into the exterior profile.
-/

noncomputable section

namespace NavierStokes.LocalHeatFormula

open Set
open scoped ContDiff

end NavierStokes.LocalHeatFormula
