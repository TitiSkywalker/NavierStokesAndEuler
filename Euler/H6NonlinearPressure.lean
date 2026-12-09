module

public import Euler.H6TransportSource
public import Aesop.BuiltinRules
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Finset

@[expose] public section

/-! Source18 for the actual coercively constructed pressure of the nonlinear transport source. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory InnerProductSpace EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerVectorCylinder
  EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights EulerH6Pressure
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual strong-jet Hq blocks equal the classical external-word Hq norms of any smooth representative. -/
theorem blockNorm_eq_classical {s q n} {U}
    (J : SpatialJet period standardDirection s U) (h : n + q ≤ s)
    f
    (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    blockNorm period J q n = wordSobolevNorm period q n f := by
  rw [blockNorm_eq_word_sizes J h]
  apply sum_congr rfl
  intro w _
  rw [sobolevSize_eq period (SpatialJet.derivativeJet J w h)]
  exact EulerStrongSmoothJet.jet_sobolevNorm_eq period (J.word w)
    (SpatialJet.derivativeJet J w h) (iteratedFieldDerivative period w f)
    (EulerStrongSmoothJet.jet_word_ae period (by omega) U J w f hrep hf)
    (iteratedFieldDerivative_smooth period w f hf)

/-- Source18's shifted H⁶ estimate for the genuine pressure of b·∇e.
The largest velocity order is N+1 and the largest pressure order is N. -/
theorem nonlinear_pressure_shifted_bound {s} {A} {F}
    (K : CoefficientJet period standardDirection s A)
    (J : SpatialJet period standardDirection s F)
    κ m c hc
    hpos
    N (hN : N + 6 ≤ s) ρ Rc M (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    b (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period))
    (hsource : (F : LiftDomain period → Vector3) =ᵐ[liftMeasure period] transportField period 3 b e) :
    (∑ n ∈ range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
      blockNorm period (J.solvePressure K κ m c hc hpos) 6 n) ≤
      4 * M * productConstant period 3 *
        (∑ l ∈ range (N+2), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ range (N+2), (j : ℝ) * weight ρ j * wordSobolevNorm period 6 j e) := by
  have hp := pressure_shifted_Hq_bound K J κ m c hc hpos N hN (by omega)
    ρ Rc M hρ hRc hM hbase hsmall hcoeff
  rw [(show (∑ n ∈ range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * blockNorm period J 6 n) =
      ∑ n ∈ range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
        wordSobolevNorm period 6 n (transportField period 3 b e) by
      apply sum_congr rfl
      intro n hn
      rw [blockNorm_eq_classical period J (by have := mem_range.1 hn; omega) _ hsource (show ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportField period 3 b e) x) by
          apply smooth_sum period univ
          intro i _ x
          apply (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period _ e he x))])] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left
      (transport_shifted_weighted_bound period 3 (N+1) ρ hρ b e hb he hbL2 heL2)
      (show 0 ≤ 2*M by linarith)).trans_eq (by ring))

end EulerH6Nonlinear
