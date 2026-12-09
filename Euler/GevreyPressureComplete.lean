module

public import Euler.GevreyPressureEnergy
public import Aesop.BuiltinRules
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! Complete finite-cutoff pressure commutator bounds for both actual source components. -/

noncomputable section

namespace EulerGevreyPressureEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBasePressureCommutator EulerGevreyPressureTransport EulerH6Nonlinear
  EulerSobolevTransportCommutator EulerSobolevCoefficientPressure EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- Monotonicity of the actual coefficient derivative blocks in their fixed Sobolev index. -/
theorem coefficientBlock_mono {s p q} (hpq : p ≤ q) {A}
    (K : CoefficientJet period standardDirection s A) n :
    coefficientBlock period K p n ≤ coefficientBlock period K q n := by
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpq)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : p+1 ≤ q+1))
      (fun r _ _ => (boundLevel_nonneg K : 0 ≤ boundLevel period K (n+r))))
    (Finset.sum_nonneg (fun r _ => (boundLevel_nonneg K : 0 ≤ boundLevel period K (n+r))))
    (pow_nonneg (by norm_num) q)

/-- Actual base transport-pressure commutators are bounded by the product of the two velocity energies at the same cutoff. -/
theorem nonlinear_basePressure_bound {s} hs {A}
    K
    (K0 : CoefficientJet period standardDirection 6 A)
    κ m c hc
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    N hN ρ Rc M (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    L hL
    (u v : SobolevSpace period (s+1)) :
    basePressureNorm period K0 N hN ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (448*baseCoefficientSum period K0)*(8*M*(5460*lowerProductConstant period 3))*
        weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := (basePressureNorm_lower period K0 N hN ρ hρ _).trans
    ((mul_le_mul_of_nonneg_left (transportPressure_lower period hs K κ m c hc hpos N (by omega) ρ Rc M hρ hRc hM hbase hsmall (fun l hl hn => (coefficientBlock_mono period (by norm_num : 5 ≤ 6) K l).trans (hcoeff l hl hn) : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 5 l ≤ Rc^l*(l.factorial : ℝ)^2) L hL u v) (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K0))).trans_eq (by ring))

/-- Both actual commutators of the order-zero pressure are controlled by the unshifted source norm. -/
theorem source_pressure_commutators {s} {A}
    K
    (K0 : CoefficientJet period standardDirection 6 A)
    κ m c hc
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    N hN ρ Rc M (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (f : SobolevSpace period s) :
    externalPressureNorm period K N ρ (pressureSobolevOperator period K κ m c hc hpos f) +
      basePressureNorm period K0 N hN ρ (pressureSobolevOperator period K κ m c hc hpos f) ≤
      (2*M*(weightedCoefficient period K 6 N ρ + 448*baseCoefficientSum period K0))*weightedNorm period 6 N ρ f := by
  have hA := add_le_add (externalPressureNorm_unshifted period K N hN ρ hρ (pressureSobolevOperator period K κ m c hc hpos f)) (basePressureNorm_unshifted period K0 N hN ρ hρ (pressureSobolevOperator period K κ m c hc hpos f))
  simp only [← add_mul] at hA
  exact hA.trans ((mul_le_mul_of_nonneg_left (weightedNorm_pressure period K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff f) (add_nonneg
    (weightedCoefficient_nonneg period K 6 N ρ hρ)
    (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K0)))).trans_eq (by ring))

end EulerGevreyPressureEnergy
