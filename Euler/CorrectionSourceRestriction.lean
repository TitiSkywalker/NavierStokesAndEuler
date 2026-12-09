module

public import Euler.CorrectionLowerData
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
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
public import Euler.SobolevCorrectionCompatibility

@[expose] public section

/-! The actual nonlinear correction source is identical across compatible Sobolev levels. -/

noncomputable section

namespace EulerCorrectionSourceRestriction

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerAsymmetricTransport
  EulerSobolevNonlinearCompatibility EulerSobolevCorrectionCompatibility EulerCorrectionOperators
  EulerCorrectionLowerData EulerGevreyOrderZero
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual quadratic transport field restricts to the same lower-order transport. -/
theorem truncate_transport {q} hq
    L hL
    u v :
    truncateOperator period q (transportBilinear period (by omega : 6 ≤ q+1) L hL u v) =
      transportBilinear period hq L hL (truncateOperator period (q+1) u) (truncateOperator period (q+1) v) := by
  have h := restrict_asymmetricTransport period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
    L hL (truncateOperator period (q+1) u) v
  rw [asymmetricTransport_eq period (by omega : 6 ≤ q+1) L hL u v] at h
  exact h.trans (asymmetricTransport_eq period hq L hL
    (truncateOperator period (q+1) u) (truncateOperator period (q+1) v))

/-- Restricting the literal nonlinear raw source gives the raw source of the actual lower data. -/
theorem truncate_rawSource {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q+1)+1)) :
    truncateOperator period q (D.rawSource period (by omega : 6 ≤ q+1) t u) =
      (lowerData period D KG KL KQ hG hL hQ).rawSource period hq t (truncateOperator period (q+1) u) := by
  let L := velocityComponents D.κ D.direction
  have hL1 := velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound
  rw [correctionData_rawSource_split period D (by omega : 6 ≤ q+1),map_add]
  simp only [correctionData_rawSource_split period (lowerData period D KG KL KQ hG hL hQ) hq]
  exact congrArg₂ (fun x y => x+y) (truncate_transport period hq L hL1 (D.approximation t+u) u) (restrict_orderZeroSource period (by omega : 6 ≤ q+1) hq (by omega : q ≤ q+1)
      L hL1 (D.linear.coefficient t) (D.linear.jet t) (KL t) (fun i => (D.quadratic i).coefficient t)
      (fun i => (D.quadratic i).jet t) (KQ · t) (D.approximation t) (D.residual t)
      (truncateOperator period (q+1) u))

/-- The actual projected nonlinear mild source commutes exactly with Sobolev restriction. -/
theorem truncate_source {q : ℕ} (hq : 6 ≤ q) {T : ℝ}
    (D : CorrectionData period (q+1) (Icc (0 : ℝ) T))
    (KG : ∀ t, CoefficientJet period standardDirection q (D.metric.coefficient t))
    (KL : ∀ t, CoefficientJet period standardDirection q (D.linear.coefficient t))
    (KQ : ∀ i t, CoefficientJet period standardDirection q ((D.quadratic i).coefficient t))
    (hG : Continuous (fun t => coefficientSobolevOperator period (KG t)))
    (hL : Continuous (fun t => coefficientSobolevOperator period (KL t)))
    (hQ : ∀ i, Continuous (fun t => coefficientSobolevOperator period (KQ i t)))
    (t : Icc (0 : ℝ) T) (u : SobolevSpace period ((q+1)+1)) :
    truncateOperator period q ((D.coefficients period (by omega : 6 ≤ q+1)).apply t u) =
      ((lowerData period D KG KL KQ hG hL hQ).coefficients period hq).apply t (truncateOperator period (q+1) u) := by
  change truncateOperator period q (-projectedSourceOperator period (D.metric.jet t) D.κ D.direction
    D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period (by omega : 6 ≤ q+1) t u)) =
    -projectedSourceOperator period (KG t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t)
      ((lowerData period D KG KL KQ hG hL hQ).rawSource period hq t (truncateOperator period (q+1) u))
  simp only [map_neg]
  exact (congrArg Neg.neg (restrict_projectedSource period (by omega : q ≤ q+1) (D.metric.jet t) (KG t)
      D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t) (D.rawSource period (by omega : 6 ≤ q+1) t u))).trans
    (congrArg (-projectedSourceOperator period (KG t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t) ·)
      (truncate_rawSource period hq D KG KL KQ hG hL hQ t u))

end EulerCorrectionSourceRestriction
