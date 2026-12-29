module
public import NavierStokes.PhysicalWaveSum
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Spatial and temporal bounds in terms of the physical similarity scale

A bound on the similarity radius, together with a small physical scale,
forces the spacetime point to approach the singular point `(1, 0)`.
-/

noncomputable section

namespace NavierStokes.LocalScaleGeometry

open PhysicalWaveSum (physicalQ)

end NavierStokes.LocalScaleGeometry
