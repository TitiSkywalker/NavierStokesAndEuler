module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The sharp scalar estimate for forced kinetic energy

Regularizing the square root removes the apparent singularity at zero energy.
The estimate requires derivatives only in the interior of the time interval.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.SharpEnergyBound

end NavierStokesR3.SharpEnergyBound
