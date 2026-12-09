module

public import Euler.SobolevPressureResolvent
public import Euler.AsymmetricTransport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact consistency of actual products, transport, and pressure across the Sobolev scale. -/

noncomputable section

namespace EulerSobolevNonlinearCompatibility

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerSobolevTransport EulerAsymmetricTransport
  EulerSobolevCoefficientPressure EulerGevreyOrderZero EulerCorrectionOperators EulerVectorCylinder
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance nonlinearCompatGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance nonlinearCompatSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance nonlinearCompatBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period q →L[ℝ] SobolevSpace period q →L[ℝ] SobolevSpace period q) := inferInstance

/-- Actual Sobolev products restrict to the same pointwise product at every lower algebra level. -/
theorem restrict_productHq {p q} hp hq (hqp : q ≤ p)
    L hL u v :
    restrictOperator period hqp (productHq period hp L hL u v) =
      productHq period hq L hL (restrictOperator period hqp u) (restrictOperator period hqp v) := by
  apply value_injective period
  simp only [value_restrictOperator, productHq_value]
  exact scalarProduct_of_value_eq period (by omega : 3 ≤ p) (by omega : 3 ≤ q) L u
    (restrictOperator period hqp u) rfl (value period v)

/-- Actual asymmetric transport restricts to the identical lower-order nonlinear field. -/
theorem restrict_asymmetricTransport {p q} hp hq (hqp : q ≤ p)
    L hL
    u v :
    restrictOperator period hqp (asymmetricTransport period hp L hL u v) =
      asymmetricTransport period hq L hL (restrictOperator period hqp u)
        (restrictOperator period (Nat.succ_le_succ hqp) v) := by
  simp [asymmetricTransport_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [restrict_productHq period hp hq hqp (L i) (hL i) u (derivativeOperator period p i v), restrictOperator_derivative period hqp i v]

/-- The genuine pointwise coefficient action is independent of the chosen Sobolev order. -/
theorem restrict_coefficient {p q} hqp {A}
    (KP : CoefficientJet period standardDirection p A) (KQ : CoefficientJet period standardDirection q A)
    u :
    restrictOperator period hqp (coefficientSobolevOperator period KP u) =
      coefficientSobolevOperator period KQ (restrictOperator period hqp u) := by
  apply value_injective period
  simp only [value_restrictOperator, coefficientSobolevOperator_value]

/-- The actual coercive pressure solve agrees at every Sobolev order by its unique L² value. -/
theorem restrict_pressure {p q} hqp {A}
    KP (KQ : CoefficientJet period standardDirection q A)
    κ m c hc
    hpos (u : SobolevSpace period p) :
    restrictOperator period hqp (pressureSobolevOperator period KP κ m c hc hpos u) =
      pressureSobolevOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  simp only [value_restrictOperator, pressureSobolevOperator_value]

/-- The projected Euler forcing is exactly consistent across the finite Sobolev scale. -/
theorem restrict_projectedSource {p q} hqp {A}
    KP (KQ : CoefficientJet period standardDirection q A)
    κ m c hc
    hpos (u : SobolevSpace period p) :
    restrictOperator period hqp (projectedSourceOperator period KP κ m c hc hpos u) =
      projectedSourceOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  simp only [value_restrictOperator, projectedSourceOperator_value]

end EulerSobolevNonlinearCompatibility
