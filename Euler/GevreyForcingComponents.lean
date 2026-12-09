module

public import Euler.WeightedForcingAlgebra
public import Euler.GevreyBaseTransport
public import Euler.GevreyPressureEnergy
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Literal differentiated forcing arrays and their actual finite Gevrey norms. -/

noncomputable section

namespace EulerGevreyForcingComponents

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators
  EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerGevreyMetricComparison
  EulerSobolevWordLevel EulerSobolevTransportCommutator EulerGevreyPressureEnergy EulerBasePressureCommutator
  EulerGevreyBaseTransport

variable (period : ℝ) [Fact (0 < period)]

/-- A finite family of actual base-word derivatives is controlled by its genuine derivative-sum norm. -/
theorem forcing_le_jetSum {ι} [Fintype ι] order ρ (hρ : 0 < ρ)
    (f : ι → LiftL2 period) (J : ∀ i, SpatialJet period standardDirection 6 (f i)) :
    weightedForcingSum ρ order (fun i => baseWordValues period (J i)) ≤
      ∑ i, weight ρ (order i)*(J i).sobolevNorm := by
  apply sum_le_sum
  intro i _
  have h := familyNorm_le_sum_norm (baseWordValues period (J i))
  rw [sum_baseWordValues_norm] at h
  exact mul_le_mul_of_nonneg_left h (weight_pos hρ (order i)).le

/-- The actual differentiated order-zero source is controlled by its finite weighted Sobolev norm. -/
theorem sourceForcing_weighted_bound {s} N hN ρ (hρ : 0 < ρ)
    (f : SobolevSpace period s) :
    weightedForcingSum ρ (fun I => I.1.val) (energyValues period 6 N hN f) ≤ weightedNorm period 6 N ρ f := (forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ
      (fun I => (toJet period f).word I.2)
      (fun I => EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period f) I.2 (by have := I.1.isLt; omega))).trans_eq ((show (∑ I : ExternalWord N, weight ρ I.1.val *
      (EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period f) I.2 (by have := I.1.isLt; omega)).sobolevNorm) =
      ∑ I : ExternalWord N, weight ρ I.1.val * sumNorm period
        (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) f) by
      apply Finset.sum_congr rfl
      intro I _
      rw [sumNorm_wordAtLevel]).trans (weighted_word_sums period 6 N hN ρ f))

/-- The literal base derivatives of the external transport commutator. -/
def externalTransportForcing {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I =>
  baseWordValues period (toJet period (externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v))

/-- The actual external transport forcing is bounded by the already proved commutator norm. -/
theorem externalTransportForcing_bound {s} hs N hN
    ρ (hρ : 0 < ρ) L hL
    (u v : SobolevSpace period (s+1)) :
    weightedForcingSum ρ (fun I => I.1.val) (externalTransportForcing period hs N hN L hL u v) ≤
      weightedCommutatorNorm period hs N hN ρ L hL u v := by
  have h := forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ _
    (fun I => toJet period (externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v))
  simp [← sumNorm_eq_jet] at h
  exact h.trans_eq (by simp [Fintype.sum_sigma, weightedCommutatorNorm, mul_sum])

/-- The literal base derivatives of the actual external coefficient-pressure commutator. -/
def externalPressureForcing {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I =>
  baseWordValues period (commutatorJet K (toJet period p) I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s))

/-- The actual differentiated external pressure forcing is controlled by its proved H⁶ commutator sum. -/
theorem externalPressureForcing_bound {s} {A}
    (K : CoefficientJet period standardDirection s A)
    N hN ρ (hρ : 0 < ρ) p :
    weightedForcingSum ρ (fun I => I.1.val) (externalPressureForcing period K N hN p) ≤
      externalPressureNorm period K N ρ p := by
  apply (forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ _
      (fun I => commutatorJet K (toJet period p) I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s))).trans_eq
  rw [Fintype.sum_sigma, externalPressureNorm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  simp only [commutatorBlock, mul_sum]
  apply sum_congr rfl
  intro w _
  rw [sobolevSize_eq period (commutatorJet K (toJet period p) w (by have := n.isLt; omega : n.val+6 ≤ s))]

/-- The literal base derivative commutator of G with each external pressure derivative. -/
def basePressureForcing {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I a =>
  (SpatialJet.multiply K
    (SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega))).word a.2 -
    A.operator ((SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega)).word a.2)

/-- The actual base pressure forcing is controlled by the previously proved lower-order pressure commutator norm. -/
theorem basePressureForcing_bound {s} {A}
    (K : CoefficientJet period standardDirection 6 A)
    N hN ρ (hρ : 0 < ρ) (p : SobolevSpace period s) :
    weightedForcingSum ρ (fun I => I.1.val) (basePressureForcing period K N hN p) ≤
      basePressureNorm period K N hN ρ p := by
  exact (sum_le_sum (s := (univ : Finset (ExternalWord N))) (fun I _ =>
      mul_le_mul_of_nonneg_left ((fun {s : ℕ} {A : SmoothCoefficient period}
        (K : CoefficientJet period standardDirection 6 A)
        N hN (p : SobolevSpace period s) I ↦ show familyNorm (basePressureForcing period K N hN p I) ≤
          ∑ r ∈ range 7, commutatorBlock K
            (SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega)) 0 r by
          apply (familyNorm_le_sum_norm _).trans_eq
          rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
          apply sum_congr rfl
          intro r _
          have sobolevSize_order_zero (f : LiftL2 period) :
              sobolevSize period (directions := standardDirection) 0 f = ‖f‖ := sobolevSize_eq period (SpatialJet.zero f)
          simp [commutatorBlock, sobolevSize_order_zero, basePressureForcing]) K N hN p I) (weight_pos hρ I.1.val).le)).trans_eq (by simp [Fintype.sum_sigma, basePressureNorm, basePressureBlock, mul_sum])

end EulerGevreyForcingComponents
