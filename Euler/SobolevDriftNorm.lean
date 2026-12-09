module

public import Euler.FunctionalVelocity
public import Euler.SobolevWordLevel
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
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
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Genuine finite-Sobolev norms of the small four-component transport drift. -/

noncomputable section

namespace EulerSobolevDriftNorm

open MeasureTheory Filter EulerSobolev EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure
  EulerH6Nonlinear EulerJetProductBounds EulerSobolevGevreyOperators EulerSobolevWordLevel
  EulerFunctionalVelocity EulerStrongSmoothJet EulerVectorCylinder EulerRealCylinder
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Postcomposition of an actual derivative coordinate with the fixed drift map. -/
def driftWordOperator {s : ℕ} (L : Vector3 →L[ℝ] Domain 4) (w : SobolevWord s) :
    SobolevSpace period s →L[ℝ] Lp (Domain 4) 2 (liftMeasure period) :=
  (L.compLpL 2 (liftMeasure period)).comp (wordOperator period w)

/-- The exact sum of L² norms of drift derivatives at one total derivative order. -/
def driftLevelNorm {s : ℕ} (n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ w : Fin n → Fin 4, ‖L.compLpL 2 (liftMeasure period) ((toJet period u).word w)‖

/-- The drift norm at one external order, including all derivatives in the fixed base Sobolev block. -/
def driftBlockNorm {s : ℕ} (q n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ r ∈ range (q+1), driftLevelNorm period (n+r) L u

/-- The weighted genuine drift norm, retaining cancellations in the fixed velocity map. -/
def weightedDriftNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (L : Vector3 →L[ℝ] Domain 4)
    (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ range (N+1), EulerPacketWeights.weight ρ n * driftBlockNorm period q n L u

theorem driftWordOperator_eq {s n} hn L
    (w : Fin n → Fin 4) (u : SobolevSpace period s) :
    L.compLpL 2 (liftMeasure period) ((toJet period u).word w) =
      driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩ u := by
  simp only [toJet_word period u hn]
  rfl

theorem driftLevelNorm_nonneg {s} n L
    (u : SobolevSpace period s) : 0 ≤ driftLevelNorm period n L u :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem weightedDriftNorm_nonneg {s} q N ρ (hρ : 0 < ρ)
    L (u : SobolevSpace period s) :
    0 ≤ weightedDriftNorm period q N ρ L u := Finset.sum_nonneg fun n _ => mul_nonneg (EulerPacketWeights.weight_pos hρ n).le
    ((fun {s : ℕ} (q n : ℕ) (L : Vector3 →L[ℝ] Domain 4)
      (u : SobolevSpace period s) ↦ ((Finset.sum_nonneg fun _ _ => driftLevelNorm_nonneg period _ L u) : 0 ≤ driftBlockNorm period q n L u)) q n L u)

/-- Joint continuity in radius and field follows directly from finite sums of continuous linear coordinates. -/
theorem continuous_weightedDriftNorm_pair {s} q N (hN : N+q ≤ s)
    L :
    Continuous (fun p : ℝ × SobolevSpace period s => weightedDriftNorm period q N p.1 L p.2) := by
  apply continuous_finsetSum
  intro n hn
  exact (show Continuous (fun p => EulerPacketWeights.weight p.1 n) by
      unfold EulerPacketWeights.weight
      fun_prop).mul (((fun {s q n : ℕ} (h : n+q ≤ s) L ↦ show Continuous (driftBlockNorm period (s := s) q n L) by
      apply continuous_finsetSum
      intro r hr
      exact (fun {s n : ℕ} (hn : n ≤ s) ↦ show Continuous (driftLevelNorm period (s := s) n L) by
          unfold driftLevelNorm
          apply continuous_finsetSum
          intro w _
          simp_rw [driftWordOperator_eq period hn]
          apply (driftWordOperator period L ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩).continuous.norm) (by have := mem_range.1 hr; omega))
    (by have := mem_range.1 hn; omega : n+q ≤ s) L).comp continuous_snd)

theorem continuous_weightedDriftNorm {s} q N (hN : N+q ≤ s) ρ
    L : Continuous (weightedDriftNorm period (s := s) q N ρ L) :=
  (continuous_weightedDriftNorm_pair period q N hN L).comp (continuous_const.prodMk continuous_id)

theorem weightedDriftNorm_add_le {s} q N (hN : N+q ≤ s) ρ (hρ : 0 < ρ)
    L (u v : SobolevSpace period s) :
    weightedDriftNorm period q N ρ L (u+v) ≤
      weightedDriftNorm period q N ρ L u + weightedDriftNorm period q N ρ L v := by
  unfold weightedDriftNorm
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (EulerPacketWeights.weight_pos hρ n).le
  unfold driftBlockNorm
  rw [← sum_add_distrib]
  exact sum_le_sum fun r hr => (fun {s n : ℕ} (hn : n ≤ s) L
      (u v : SobolevSpace period s) ↦ show driftLevelNorm period n L (u+v) ≤ driftLevelNorm period n L u + driftLevelNorm period n L v by
      unfold driftLevelNorm
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro w _
      simp_rw [driftWordOperator_eq period hn]
      simp only [map_add]
      exact norm_add_le _ _)
    (by have := mem_range.1 hn; have := mem_range.1 hr; omega) L u v

/-- The coarse comparison is used for the correction field, not for the prescribed drift. -/
theorem driftLevelNorm_le {s} n L
    (u : SobolevSpace period s) :
    driftLevelNorm period n L u ≤ ‖L‖ * levelNorm period (toJet period u) n := by
  rw [levelNorm_eq_words, mul_sum]
  exact sum_le_sum fun w _ =>
    ((L.compLpL 2 (liftMeasure period)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _))

theorem weightedDriftNorm_velocityMap_le {s} q N ρ (hρ : 0 < ρ)
    L (hL : ∀ i, ‖L i‖ ≤ 1) (u : SobolevSpace period s) :
    weightedDriftNorm period q N ρ (velocityMap L) u ≤ 4 * weightedNorm period q N ρ u := ((fun {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
      (L : Vector3 →L[ℝ] Domain 4) (u : SobolevSpace period s) ↦ show weightedDriftNorm period q N ρ L u ≤ ‖L‖ * weightedNorm period q N ρ u by
      unfold weightedDriftNorm weightedNorm
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      exact (mul_le_mul_of_nonneg_left (show driftBlockNorm period q n L u ≤ ‖L‖ * blockNorm period (toJet period u) q n by
          unfold driftBlockNorm blockNorm
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun r _ => driftLevelNorm_le period (n+r) L u) (EulerPacketWeights.weight_pos hρ n).le).trans_eq (by ring)) q N ρ hρ (velocityMap L) u).trans
    (mul_le_mul_of_nonneg_right ((show ‖velocityMap L‖ ≤ 4 by
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro z
        calc
          ‖velocityMap L z‖ ≤ ∑ i : Fin 4, ‖velocityMap L z i‖ := EulerSobolevDerivativeNorm.norm_le_sum_coordinates 4 _
          _ ≤ ∑ _i : Fin 4, ‖z‖ := Finset.sum_le_sum fun i _ =>
            ((L i).le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right (hL i) (norm_nonneg z))
          _ = _ := by simp)) (weightedNorm_nonneg period q N ρ hρ u))

section Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- External-word Sobolev blocks equal the sum over the corresponding total derivative orders. -/
theorem wordSobolevNorm_eq_total q n (f : LiftDomain period → F) :
    wordSobolevNorm period q n f = ∑ r ∈ range (q+1),
      ∑ w : Fin (n+r) → Fin 4, (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal := by
  induction n generalizing f with
  | zero =>
    simp [wordSobolevNorm_zero, liftSobolevNorm]
    apply sum_congr rfl
    intro r _
    rw [Nat.zero_add]
  | succ n ih =>
    rw [wordSobolevNorm_succ]
    simp_rw [ih]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [show n+1+r = (n+r)+1 by omega, ← Fintype.sum_prod_type']
    symm
    exact Fintype.sum_equiv (SpatialJet.wordSnocEquiv (n+r))
      (fun w => (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal)
      (fun v => (eLpNorm (iteratedFieldDerivative period v.2
        (EulerTransportDerivatives.fieldDerivative period (standardDirection v.1) f)) 2 (liftMeasure period)).toReal)
      (fun w => by
        change (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal =
          (eLpNorm (iteratedFieldDerivative period (Fin.init w)
            (EulerTransportDerivatives.fieldDerivative period (standardDirection (w (Fin.last (n+r)))) f)) 2
              (liftMeasure period)).toReal
        rw [word_init_last period w f])

end Classical

theorem driftLevelNorm_eq_classical {s n} (hn : n ≤ s) L
    (u : SobolevSpace period s) f
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftLevelNorm period n L u = ∑ w : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period)).toReal := by
  apply sum_congr rfl
  intro w _
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((fun {s n : ℕ} (hn : n ≤ s) (L : Vector3 →L[ℝ] Domain 4)
      (w : Fin n → Fin 4) (u : SobolevSpace period s) f
      (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
      (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) ↦ show (L.compLpL 2 (liftMeasure period) ((toJet period u).word w) : LiftDomain period → Domain 4)
        =ᵐ[liftMeasure period] iteratedFieldDerivative period w (L ∘ f) by
      rw [iteratedFieldDerivative_postcomp period L w f hf]
      filter_upwards [L.coeFn_compLpL ((toJet period u).word w),
        jet_word_ae period hn (value period u) (toJet period u) w f hu hf] with x hx hy
      rw [hx, hy]
      rfl) hn L w u f hu hf))

/-- The rough drift block is exactly the classical external-word Sobolev norm on every smooth representative. -/
theorem driftBlockNorm_eq_classical {s q n} (h : n+q ≤ s) L
    (u : SobolevSpace period s) f
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    driftBlockNorm period q n L u = wordSobolevNorm period q n (L ∘ f) := by
  rw [wordSobolevNorm_eq_total]
  apply sum_congr rfl
  intro r hr
  exact driftLevelNorm_eq_classical period (by have := mem_range.1 hr; omega) L u f hu hf

/-- Exact representative identity for the finite weighted drift norm. -/
theorem weightedDriftNorm_eq_classical {s} q N (hN : N+q ≤ s) ρ
    L (u : SobolevSpace period s) f
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedDriftNorm period q N ρ L u =
      ∑ n ∈ range (N+1), EulerPacketWeights.weight ρ n * wordSobolevNorm period q n (L ∘ f) := by
  apply sum_congr rfl
  intro n hn
  rw [driftBlockNorm_eq_classical period (by have := mem_range.1 hn; omega) L u f hu hf]

end EulerSobolevDriftNorm
