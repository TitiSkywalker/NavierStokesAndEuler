module

public import Euler.SobolevDriftNorm
public import Euler.DriftPreservingTransport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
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
open Filter

@[expose] public section

/-! Sharp drift-preserving transport and pressure estimates for actual finite Sobolev fields. -/

noncomputable section

namespace EulerSobolevDriftTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevWordLevel EulerSobolevTransport EulerSobolevL2Product
  EulerFunctionalVelocity EulerH6Nonlinear EulerVectorCylinder EulerExternalTransportCommutator
  EulerSobolevGevreyProduct EulerSobolevHeat EulerSobolevTransportCommutator
  EulerSobolevCoefficientPressure EulerGevreyPressureTransport EulerSobolevDriftNorm EulerDriftPreservingTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine finite-Sobolev commutator retains the actual small drift norm in its radius-loss factor. -/
theorem weightedCommutator_drift_bound {s} hs N hN
    ρ (hρ : 0 < ρ) L hL
    (u v : SobolevSpace period (s+1)) :
    weightedCommutatorNorm period hs N hN ρ L hL u v ≤
      (productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Tendsto U atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Tendsto V atTop (𝓝 v) := smoothApprox_tendsto period v
  apply le_of_tendsto_of_tendsto (((continuous_weightedCommutatorNorm period hs N hN ρ L hL).tendsto (u,v) : Tendsto
      (fun p => weightedCommutatorNorm period hs N hN ρ L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (weightedCommutatorNorm period hs N hN ρ L hL u v))).comp (hU.prodMk_nhds hV : Tendsto (fun n => (U n,V n)) atTop (𝓝 (u,v)))) ((((continuous_weightedDriftNorm period 6 N (by omega) ρ (velocityMap L) : Continuous (weightedDriftNorm period (s := s+1) 6 N ρ (velocityMap L))).tendsto u |>.comp hU).const_mul ((productConstant period 3)*ρ⁻¹)).mul ((continuous_weightedLoss period 6 N (by omega) ρ : Continuous (weightedLoss period (s := s+1) 6 N ρ)).tendsto v |>.comp hV) : Tendsto (fun n => (productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) (U n)*weightedLoss period 6 N ρ (V n))
      atTop (𝓝 ((productConstant period 3)*ρ⁻¹*weightedDriftNorm period 6 N ρ (velocityMap L) u*weightedLoss period 6 N ρ v)))
  apply Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  change weightedCommutatorNorm period hs N hN ρ L hL (U n) (V n) ≤
    productConstant period 3 * ρ⁻¹ * weightedDriftNorm period 6 N ρ (velocityMap L) (U n) * weightedLoss period 6 N ρ (V n)
  rw [weightedDriftNorm_eq_classical period 6 N (by omega) ρ (velocityMap L) (U n) f hf hfs]
  exact weightedCommutator_drift_smooth period hs N hN ρ hρ L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

/-- The actual rough finite-Sobolev pressure estimate retains the small drift norm. -/
theorem transportPressure_shifted_drift {s} hs {A}
    (K : CoefficientJet period standardDirection s A)
    κ m c hc
    hpos
    N (hN : N+6 ≤ s) ρ Rc M (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    L hL
    u v :
    shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) u*weightedLoss period 6 (N+1) ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Tendsto U atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Tendsto V atTop (𝓝 v) := smoothApprox_tendsto period v
  apply le_of_tendsto_of_tendsto (((continuous_shiftedPressureNorm period N hN ρ : Continuous (shiftedPressureNorm period (s := s) N ρ)).tendsto _).comp (((transportPressure_continuous period hs K κ m c hc hpos L hL).tendsto (u,v) : Tendsto
      (fun p => transportPressure period hs K κ m c hc hpos L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (transportPressure period hs K κ m c hc hpos L hL u v))).comp (hU.prodMk_nhds hV : Tendsto (fun n => (U n,V n)) atTop (𝓝 (u,v))))) ((((continuous_weightedDriftNorm period 6 (N+1) (by omega) ρ (velocityMap L) : Continuous (weightedDriftNorm period (s := s+1) 6 (N+1) ρ (velocityMap L))).tendsto u |>.comp hU).const_mul (4*M*productConstant period 3)).mul ((continuous_weightedLoss period 6 (N+1) (by omega) ρ : Continuous (weightedLoss period (s := s+1) 6 (N+1) ρ)).tendsto v |>.comp hV) : Tendsto (fun n => (4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) (U n)*weightedLoss period 6 (N+1) ρ (V n))
      atTop (𝓝 ((4*M*productConstant period 3)*weightedDriftNorm period 6 (N+1) ρ (velocityMap L) u*weightedLoss period 6 (N+1) ρ v)))
  apply Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  change shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL (U n) (V n)) ≤
    (4*M*productConstant period 3) * weightedDriftNorm period 6 (N+1) ρ (velocityMap L) (U n) * weightedLoss period 6 (N+1) ρ (V n)
  rw [weightedDriftNorm_eq_classical period 6 (N+1) (by omega) ρ (velocityMap L) (U n) f hf hfs]
  exact transportPressure_shifted_drift_smooth period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff
    L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSobolevDriftTransport
