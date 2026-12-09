module

public import Euler.GevreyNonlinearEstimate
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
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
open Real

@[expose] public section

/-! Actual metric Gevrey energies, fixed norm conversion, and nonlinear scalar growth bounds. -/

noncomputable section

namespace EulerGevreyMetricEstimate

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSobolevGevreyOperators EulerSobolevTransportCommutator EulerGevreyMetricComparison
  EulerWeightedCylinderEnergy EulerFiniteMetricEnergy EulerGevreyLowNorms EulerBaseWordMetric
  EulerPacketWeights

variable (period : ℝ) [Fact (0 < period)]

/-- The actual fixed-base metric Gevrey energy of one complete Sobolev field. -/
def energyNorm {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : ℝ :=
  weightedMetricSum ρ (fun I => I.1.val) K (energyValues period 6 N hN u)

/-- The actual metric radius-loss quantity at the same cutoff. -/
def energyLoss {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) : ℝ :=
  weightedMetricLoss ρ (fun I => I.1.val) K (energyValues period 6 N hN u)

/-- A fixed conversion factor, with no external derivative cutoff in its definition. -/
def metricAmplification (c : ℝ) : ℝ := 1+sqrt 5461/c

theorem energyNorm_nonneg {s} N hN ρ (hρ : 0 < ρ)
    K (u : SobolevSpace period s) : 0 ≤ energyNorm period N hN ρ K u :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (weight_pos hρ I.1.val).le (sqrt_nonneg _))

theorem energyLoss_nonneg {s} N hN ρ (hρ : 0 < ρ)
    K (u : SobolevSpace period s) : 0 ≤ energyLoss period N hN ρ K u :=
  Finset.sum_nonneg (fun I _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg I.1.val) (weight_pos hρ I.1.val).le) (sqrt_nonneg _))

omit [Fact (0 < period)] in
theorem metricAmplification_one_le {c} (hc : 0 < c) : 1 ≤ metricAmplification c := by
  unfold metricAmplification
  exact le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) hc.le)

/-- Every actual retained Sobolev block is bounded by the metric energy with the fixed factor. -/
theorem weightedNorm_le_energy {s} N hN ρ (hρ : 0 < ρ)
    K (u : SobolevSpace period s) c (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedNorm period 6 N ρ u ≤ metricAmplification c*energyNorm period N hN ρ K u := by
  have h := weightedNorm_metric_lower period 6 N hN ρ hρ K u c hc hK
  rw [card_baseWord_six] at h
  change weightedNorm period 6 N ρ u ≤ (sqrt 5461/c)*energyNorm period N hN ρ K u at h
  unfold metricAmplification
  linarith only [h,(energyNorm_nonneg period N hN ρ hρ K u)]

/-- The actual radius-loss sum obeys the identical fixed metric conversion. -/
theorem weightedLoss_le_energy {s} N hN ρ (hρ : 0 < ρ)
    K (u : SobolevSpace period s) c (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedLoss period 6 N ρ u ≤ metricAmplification c*energyLoss period N hN ρ K u := by
  have h := weightedLoss_metric_lower period 6 N hN ρ hρ K u c hc hK
  rw [card_baseWord_six] at h
  change weightedLoss period 6 N ρ u ≤ (sqrt 5461/c)*energyLoss period N hN ρ K u at h
  unfold metricAmplification
  linarith only [h,(energyLoss_nonneg period N hN ρ hρ K u)]

/-- Exact scalar conversion of a Sobolev forcing polynomial to metric energy and metric radius loss. -/
theorem metric_polynomial_conversion (S0 S1 S2 D R B a E Y X Z H : ℝ)
    (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hD : 0 ≤ D) (hB : 0 ≤ B) (ha : 1 ≤ a)
    (hE0 : 0 ≤ E) (hY0 : 0 ≤ Y) (hX0 : 0 ≤ X)
    (hE : E ≤ a*X) (hY : Y ≤ a*Z)
    (hH : H ≤ S0*R+S1*E+S2*E^2+D*(B+E)*Y) :
    H ≤ S0*R+(S1*a)*X+(S2*a^2)*X^2+(D*a^2)*(B+X)*Z := by
  have ha0 : 0 ≤ a := by linarith
  calc
    H ≤ S0*R+S1*E+S2*E^2+D*(B+E)*Y := hH
    _ = S0*R+S1*E+S2*E^2+D*((B+E)*Y) := by ring
    _ ≤ S0*R+S1*(a*X)+S2*(a^2*X^2)+D*(a^2*(B+X)*Z) := (add_le_add (add_le_add (add_le_add (le_refl (S0*R))
        (mul_le_mul_of_nonneg_left hE hS1)) (mul_le_mul_of_nonneg_left (show E^2 ≤ a^2*X^2 by simpa [pow_two, mul_assoc, mul_left_comm] using mul_le_mul hE hE hE0 (mul_nonneg ha0 hX0)) hS2))
        (mul_le_mul_of_nonneg_left (show (B+E)*Y ≤ a^2*(B+X)*Z by
            exact (mul_le_mul (show B+E ≤ a*(B+X) by linarith only [hE, mul_le_mul_of_nonneg_right ha hB]) hY hY0 (mul_nonneg ha0 (add_nonneg hB hX0))).trans_eq (by ring)) hD))
    _ = _ := by ring

/-- A concrete pointwise velocity bound determined by the actual metric energy. -/
def metricVelocityBound (c B X : ℝ) : NNReal :=
  (sobolevEmbeddingConstant period 6*(B+metricAmplification c*X)).toNNReal

/-- The actual background-plus-error velocity satisfies the fixed-order bound used by the metric PDE estimate. -/
theorem velocity_ae_metric {s} N hN ρ (hρ : 0 < ρ)
    K (z e : SobolevSpace period s) c B (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) (hz : weightedNorm period 6 N ρ z ≤ B) :
    ∀ᵐ x ∂liftMeasure period, ‖value period (z+e) x‖ ≤ metricVelocityBound period c B (energyNorm period N hN ρ K e) := by
  filter_upwards [(value_ae_weighted period N (by omega : 6 ≤ s) ρ hρ (z+e))] with x hx
  exact (hx.trans (mul_le_mul_of_nonneg_left ((weightedNorm_add_le period 6 N hN ρ hρ z e).trans
      (add_le_add hz (weightedNorm_le_energy period N hN ρ hρ K e c hc hK))) (sobolevEmbeddingConstant_nonneg period 6))).trans (le_coe_toNNReal _)

end EulerGevreyMetricEstimate
