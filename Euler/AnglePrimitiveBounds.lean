module

public import Euler.AngleMeanZeroPrimitive

@[expose] public section

/-! Uniform bounds for the actual mean-zero angular primitive. -/

noncomputable section

namespace EulerAngleMeanZeroPrimitive

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end EulerAngleMeanZeroPrimitive
