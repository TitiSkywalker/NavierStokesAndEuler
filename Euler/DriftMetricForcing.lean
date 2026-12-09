module

public import Euler.DriftNonlinearEstimate
public import Euler.DriftEnergyConstants
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! The actual correction forcing in metric energy with distinct full-background and small-drift budgets. -/

noncomputable section

namespace EulerDriftMetricForcing

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyMetricEstimate EulerSobolevDriftNorm EulerFunctionalVelocity

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine seven-term correction forcing obeys the metric polynomial retaining the small drift envelope. -/
theorem correctionForcing_metric {s} hs {A}
    KG
    (KG0 : CoefficientJet period standardDirection 6 A)
    κ m c hc
    hpos
    N hN ρ Rc M B (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hbase5 : (CoefficientJet.restrict KG 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (CoefficientJet.restrict KG 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period KG 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (hG : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG r ≤ B)
    (hG0 : ∀ r ≤ 6, EulerJetProductBounds.boundLevel period KG0 r ≤ B)
    L hL
    C0 (K0 : CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, CoefficientJet period standardDirection s (C i))
    z e r
    Z0 B0 B1 A0 A2 R (hA2 : 0 ≤ A2)
    (hz : weightedNorm period 6 N ρ z ≤ Z0)
    (hb : weightedDriftNorm period 6 N ρ (velocityMap L) z ≤ B0)
    (hdz : (∑ i, weightedNorm period 6 N ρ (derivativeOperator period s i z)) ≤ B1)
    (hC0 : weightedCoefficient period K0 6 N ρ ≤ A0)
    (hC : (∑ i, weightedCoefficient period (K i) 6 N ρ) ≤ A2)
    (hr : weightedNorm period 6 N ρ r ≤ R)
    KM cM (hcM : 0 < cM)
    (hKM : ∀ v, cM^2*‖v‖^2 ≤ ⟪KM v,v⟫_ℝ) :
    let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
    weightedForcingSum ρ (fun I => I.1.val)
      (correctionForcing period hs KG KG0 N hN L hL (z+e) e f
        (pressureSobolevOperator period KG κ m c hc hpos f) (transportPressure period hs KG κ m c hc hpos L hL (z+e) e)) ≤
      EulerDriftEnergyConstants.forcingPolynomial period B M Z0 B0 B1 A0 A2 R cM Rc ρ
        (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e)
        (energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e) := by
  have h := EulerDriftNonlinearEstimate.correctionForcing_polynomial period hs KG KG0 κ m c hc hpos N hN ρ Rc M B hρ hRc hM hB
    hbase5 hbase6 hsmall hcoeff hG hG0 L hL C0 K0 C K z e r Z0 B0 B1 A0 A2 R hA2 hz hb hdz hC0 hC hr
  have hM0 : 0 ≤ M := by linarith
  have hP := productConstant_nonneg period 3
  have hz0 : 0 ≤ Z0 := (weightedNorm_nonneg period 6 N ρ hρ z).trans hz
  have hb1 : 0 ≤ B1 := (Finset.sum_nonneg (fun i _ =>
    weightedNorm_nonneg period 6 N ρ hρ (derivativeOperator period s i z))).trans hdz
  have ha0 : 0 ≤ A0 := (weightedCoefficient_nonneg period K0 6 N ρ hρ).trans hC0
  have hsf := sourceConstant_nonneg hB hM0
  have htf := transportConstant_nonneg period hB hM0
  have hlf := lossConstant_nonneg period hM0
  have hA := metric_polynomial_conversion (sourceConstant B M)
    (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+transportConstant period B M*Z0)
    (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) R B0 (metricAmplification cM)
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
    (energyNorm period N (by omega : N+6 ≤ s+1) ρ KM e) (energyLoss period N (by omega : N+6 ≤ s+1) ρ KM e) _
    (by positivity : 0 ≤ sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+ transportConstant period B M*Z0) (by positivity : 0 ≤ sourceConstant B M*A2*productConstant period 3+transportConstant period B M) (mul_nonneg hlf (add_nonneg (inv_nonneg.2 hρ.le) hRc)) ((weightedDriftNorm_nonneg period 6 N ρ hρ (velocityMap L) z).trans hb : 0 ≤ B0) (metricAmplification_one_le hcM)
    (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e)
    (energyNorm_nonneg period N (by omega : N+6 ≤ s+1) ρ hρ KM e)
    (weightedNorm_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM)
    (weightedLoss_le_energy period N (by omega : N+6 ≤ s+1) ρ hρ KM e cM hcM hKM) h
  simpa [EulerDriftEnergyConstants.forcingPolynomial,
    EulerNonlinearEnergyConstants.linearCoefficient, EulerNonlinearEnergyConstants.quadraticCoefficient,
    EulerNonlinearEnergyConstants.lossCoefficient, mul_assoc, mul_left_comm] using hA

end EulerDriftMetricForcing
