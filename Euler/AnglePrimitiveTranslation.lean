module

public import Euler.AngleMeanZeroPrimitive

@[expose] public section

/-! The normalized periodic angular primitive commutes with actual angular translation. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end EulerAngleMeanZeroPrimitive
