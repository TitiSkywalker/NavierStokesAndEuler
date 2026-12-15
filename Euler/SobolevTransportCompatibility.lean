module
public import Euler.SobolevMetricTransport
public import Euler.SobolevTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
