module

public import Euler.SobolevMetricTransport
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Euler.SobolevRestriction

@[expose] public section

/-! Exact identification of the nonlinear Sobolev transport with the operator used in metric energy. -/

noncomputable section

namespace EulerSobolevMetricTransport

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevTransport

variable (period : ℝ) [Fact (0 < period)]

/-- The derivative-losing nonlinear transport has exactly the H¹ transport used in the proved metric pairing bound. -/
theorem transportBilinear_eq_transportOperator {q : ℕ} (hq : 6 ≤ q)
    (κ : ℝ) (m : Vector3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    value period (transportBilinear period hq (velocityComponents κ m) (velocityComponents_norm κ m hκ hm) u v) =
      transportOperator period (by omega : 3 ≤ q) κ m (truncateOperator period q u)
        (restrictOperator period (by omega : 1 ≤ q+1) v) := by
  rw [transportBilinear_value, transportOperator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end EulerSobolevMetricTransport
