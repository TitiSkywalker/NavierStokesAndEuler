module

public import NavierStokes.ReferenceBounds

@[expose] public section

/-!
# Additional literal bounds in the axis and joining appendices
-/

noncomputable section

namespace NavierStokes.AppendixJoiningResults

open Set
open scoped ContDiff
open NaturalAxisCoefficients NaturalProfile ProfileHistories ReferenceBounds

end NavierStokes.AppendixJoiningResults
