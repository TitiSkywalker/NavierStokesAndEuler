module

public import Euler.DriftCorrectionForcing
public import Euler.GevreyNonlinearEstimate
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! Actual nonlinear forcing with separate full-background and drift envelopes. -/

noncomputable section

namespace EulerDriftNonlinearEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerSobolevGevreyOperators EulerGevreyCorrectionForcing
  EulerH6Nonlinear EulerSobolevTransportCommutator EulerGevreyPressureTransport EulerSobolevCoefficientPressure
  EulerGevreyMetricComparison EulerWeightedCylinderEnergy EulerGevreyRestriction EulerGevreyOrderZero
  EulerGevreyCorrectionBound EulerGevreyNonlinearEstimate EulerSobolevDriftNorm EulerFunctionalVelocity

variable (period : ℝ) [Fact (0 < period)]

/-- The literal seven-term Euler forcing has a scalar bound preserving the actual small background drift. -/
theorem correctionForcing_polynomial {s} hs {A}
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
    (hr : weightedNorm period 6 N ρ r ≤ R) :
    let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
    weightedForcingSum ρ (fun I => I.1.val)
      (correctionForcing period hs KG KG0 N hN L hL (z+e) e f
        (pressureSobolevOperator period KG κ m c hc hpos f) (transportPressure period hs KG κ m c hc hpos L hL (z+e) e)) ≤
      sourceConstant B M*R+
      (sourceConstant B M*(productConstant period 3*B1+A0+2*A2*productConstant period 3*Z0)+transportConstant period B M*Z0)*
        weightedNorm period 6 N ρ e+
      (sourceConstant B M*A2*productConstant period 3+transportConstant period B M)*(weightedNorm period 6 N ρ e)^2+
      lossConstant period M*(ρ⁻¹+Rc)*(B0+weightedNorm period 6 N ρ e)*weightedLoss period 6 N ρ e := by
  let f := orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
    (fun i => coefficientSobolevOperator period (K i)) z r (truncateOperator period s e)
  have hB0 : 0 ≤ B0 := (weightedDriftNorm_nonneg period 6 N ρ hρ (velocityMap L) z).trans hb
  have hD : weightedDriftNorm period 6 N ρ (velocityMap L) (z+e) ≤
      4*(B0+weightedNorm period 6 N ρ e) := by
    linarith only [((weightedDriftNorm_add_le period 6 N (by omega : N+6 ≤ s+1) ρ hρ (velocityMap L) z e).trans
        (add_le_add hb (weightedDriftNorm_velocityMap_le period 6 N ρ hρ L hL e))),hB0]
  exact (fun (S T D Z B P B1 A0 A2 R E Y V F H : ℝ)
      (hS : 0 ≤ S) (hT : 0 ≤ T) (hE : 0 ≤ E)
      (hV : V ≤ Z+E) (hF : F ≤ R+(P*B1+A0+2*A2*P*Z)*E+A2*P*E^2)
      (hH : H ≤ S*F+T*V*E+D*(B+E)*Y) ↦ show H ≤ S*R+(S*(P*B1+A0+2*A2*P*Z)+T*Z)*E+(S*A2*P+T)*E^2+D*(B+E)*Y by
      exact hH.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF hS)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hT) hE)) (le_refl (D*(B+E)*Y))).trans_eq (by ring))) (sourceConstant B M) (transportConstant period B M)
    (lossConstant period M*(ρ⁻¹+Rc)) Z0 B0 (productConstant period 3) B1 A0 A2 R
    (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e) (weightedNorm period 6 N ρ (z+e))
    (weightedNorm period 6 N ρ f) _
    (sourceConstant_nonneg hB (by linarith)) (transportConstant_nonneg period hB (by linarith))
    (weightedNorm_nonneg period 6 N ρ hρ e) ((weightedNorm_add_le period 6 N (by omega : N+6 ≤ s+1) ρ hρ z e).trans
        (add_le_add hz (le_refl (weightedNorm period 6 N ρ e)))) (orderZeroSource_uniform period hs N hN ρ hρ L hL C0 K0 C K z e r Z0 B1 A0 A2 R hA2 hz hdz hC0 hC hr) ((EulerDriftCorrectionForcing.correctionForcing_uniform_bound period hs KG KG0 κ m c hc hpos
            N hN ρ Rc M B hρ hRc hM hbase5 hbase6 hsmall hcoeff hG hG0 L hL (z+e) e f).trans (add_le_add (le_refl _) (show (productConstant period 3*ρ⁻¹+8*Rc*M*productConstant period 3)*
            weightedDriftNorm period 6 N ρ (velocityMap L) (z+e)*weightedLoss period 6 N ρ e ≤
            lossConstant period M*(ρ⁻¹+Rc)*(B0+weightedNorm period 6 N ρ e)*weightedLoss period 6 N ρ e by
            simpa [lossConstant] using (fun (P M Rc ρ B E Y D : ℝ)
              (hP : 0 ≤ P) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) (hρ : 0 < ρ)
              (hB : 0 ≤ B) (hE : 0 ≤ E) (hY : 0 ≤ Y) (hD : D ≤ 4*(B+E)) ↦ show (P*ρ⁻¹+8*Rc*M*P)*D*Y ≤ ((4+32*M)*P)*(ρ⁻¹+Rc)*(B+E)*Y by
                calc
                  _ ≤ (P*ρ⁻¹+8*Rc*M*P)*(4*(B+E))*Y :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (show 0 ≤ P*ρ⁻¹+8*Rc*M*P by positivity)) hY
                  _ = (4*(P*ρ⁻¹+8*Rc*M*P))*(B+E)*Y := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 4*(P*ρ⁻¹+8*Rc*M*P) ≤ ((4+32*M)*P)*(ρ⁻¹+Rc) by
                      linarith only [(mul_nonneg hP hRc),(mul_nonneg (mul_nonneg hM hP) (inv_nonneg.2 hρ.le))]) (add_nonneg hB hE)) hY) (productConstant period 3) M Rc ρ B0
              (weightedNorm period 6 N ρ e) (weightedLoss period 6 N ρ e)
              (weightedDriftNorm period 6 N ρ (velocityMap L) (z+e))
              (productConstant_nonneg period 3) (by linarith) hRc hρ hB0
              (weightedNorm_nonneg period 6 N ρ hρ e) (weightedLoss_nonneg period 6 N ρ hρ e) hD)))

end EulerDriftNonlinearEstimate
