module

public import Euler.AllOrderCorrectionData
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact repeated restriction of coherent prescribed coefficient and field data. -/

noncomputable section

namespace EulerAllOrderCorrectionData

open Set EulerCorrectionLowerData EulerCylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- Two genuine lower-data operations return precisely the prescribed lower-order data, including the approximation and residual paths. -/
theorem Data.lower_twice {T} (A : Data period T) q :
    lowerData period
      (lowerData period (A.atOrder period ((q+1)+1)) (A.metric.jet (q+1)) (A.linear.jet (q+1))
        (fun i => (A.quadratic i).jet (q+1)) (A.metric.continuous (q+1))
        (A.linear.continuous (q+1)) (fun i => (A.quadratic i).continuous (q+1)))
      (A.metric.jet q) (A.linear.jet q) (fun i => (A.quadratic i).jet q)
      (A.metric.continuous q) (A.linear.continuous q) (fun i => (A.quadratic i).continuous q) =
        A.atOrder period q := by
  unfold lowerData atOrder
  congr 1
  · simp only [A.approximation.truncate period ((q+1)+1), A.approximation.truncate period (q+1)]
  · simp only [A.residual.truncate period (q+1), A.residual.truncate period q]

end EulerAllOrderCorrectionData
