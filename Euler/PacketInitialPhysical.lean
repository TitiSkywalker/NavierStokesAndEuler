module

public import Euler.PacketInitialBounds
public import Euler.PacketFieldPhysicalSobolev
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! The high initial increment retains its small amplitude, while the
mean initial increment is O(k⁻²) without any oscillatory-graph loss. -/

noncomputable section


namespace EulerPacketInitial

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerPacketTimeProfile EulerPacketCoarseMajorant EulerPacketFiniteFrequency
  EulerPacketTailBound EulerPhysicalL2Scaling EulerCylinderPhysicalTensor EulerCylinderCoordinates

def highCost (R H : ℝ) : ℝ := fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1
def meanCost (R H : ℝ) : ℝ := fixedVelocityGradeCost R H 2+2

theorem highCost_nonneg R H (hR : 0 ≤ R) : 0 ≤ highCost R H := by
  have h1 := fixedVelocityGradeCost_nonneg R H hR 1
  have h2 := fixedVelocityGradeCost_nonneg R H hR 2
  unfold highCost
  positivity

theorem meanCost_nonneg R H (hR : 0 ≤ R) : 0 ≤ meanCost R H := by
  have h2 := fixedVelocityGradeCost_nonneg R H hR 2
  unfold meanCost
  positivity

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {N : ℕ}
  {a : ℕ → Profile} {support : Set Space}
  (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
  (S : Scales (Icc (0 : ℝ) T)) (R : ℝ)
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0=0) (t : Icc (0 : ℝ) T)
  (hN : 1 ≤ N) (C k : ℝ) (hC : 1 ≤ C) (hk : 4 ≤ k)
  (hbase : tailBase R S.H0 C N ≤ k^(1/100 : ℝ))

include hG hR ha hN hC hk hbase

theorem high_frequency_bound :
    (highField G t k⁻¹).WordBound 6 (4*R) (S.growth t*highCost R S.H0) 0 := by
  have hB0 := tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N
  have hA : k⁻¹*tailBase R S.H0 C N ≤ 1/2 := by grind [div_eq_mul_inv, mul_comm, grade_ratio_le_half]
  have h4 := fourth_power_le_frequency k _ (by linarith) hB0 hbase
  have hc1 := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 1
  have hc2 := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2
  apply (high_bound G S R hG hR ha t hN C k⁻¹ hC (inv_nonneg.2 (show 0 < k by linarith).le) hA).mono_amplitude (by linarith)
  apply mul_le_mul_of_nonneg_left _ (S.growth_pos t).le
  apply le_trans _ (normalized_low_high_le k (tailBase R S.H0 C N)
      (fixedVelocityGradeCost R S.H0 1) (fixedVelocityGradeCost R S.H0 2) (by linarith) hc2 h4)
  apply le_mul_of_one_le_left
  · positivity
  · linarith

theorem mean_frequency_bound (ha1 : (a 1).mean=0) :
    (meanField G t k⁻¹).WordBound 6 (4*R) (meanCost R S.H0/k^2) 0 := by
  have hk0 : 0 < k := by linarith
  exact (mean_bound G S R hG hR ha t hN ha1 C k⁻¹ hC (inv_nonneg.2 hk0.le) (show k⁻¹*tailBase R S.H0 C N ≤ 1/2 by simpa [div_eq_mul_inv,mul_comm] using grade_ratio_le_half k (tailBase R S.H0 C N) hk hbase)).mono_amplitude (by linarith)
    (remainder_low_high_le k _ (fixedVelocityGradeCost R S.H0 2) hk0 (fourth_power_le_frequency k _ (by linarith) (tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N) hbase))

theorem high_physical_bound ell (hell : 0 < ell) (hell1 : ell ≤ 1)
    m s :
    derivativeSum s (scale ell (fun x => high N k⁻¹ t a (t,(x,k*inner ℝ m x)))) ≤
      (ell⁻¹)^s*k^s*S.growth t*(highCost R S.H0*
        physicalDerivativeCost P (4*R) (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖)) s) := ((high_frequency_bound G S R hG hR ha t hN C k hC hk hbase).scaled_graph_derivativeSum_le (by linarith)
      (mul_nonneg (S.growth_pos t).le (highCost_nonneg R S.H0 (zero_le_one.trans hR)))
      t ell hell hell1 k m (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖)) k
      (by positivity) (by linarith) (frequencyFactor_le_linear k (by linarith) m) s).trans_eq (by ring)

theorem mean_physical_bound (ha1 : (a 1).mean=0) ell (hell : 0 < ell) (hell1 : ell ≤ 1)
    m s :
    derivativeSum s (scale ell (fun x => mean N k⁻¹ t a (t,(x,k*inner ℝ m x)))) ≤
      (ell⁻¹)^s/k^2*(meanCost R S.H0*
        physicalDerivativeCost P (4*R) ‖coordinateEquiv.symm.toContinuousLinearMap‖ s) := by
  rw [(show (fun x => mean N k⁻¹ t a (t,(x,k*inner ℝ m x))) =
      (fun x => mean N k⁻¹ t a (t,(x,0*inner ℝ m x))) by
      funext x
      rw [mean_angle G t k⁻¹ t x (k*inner ℝ m x),zero_mul])]
  exact ((mean_frequency_bound G S R hG hR ha t hN C k hC hk hbase ha1).scaled_graph_derivativeSum_le (by linarith)
      (div_nonneg (meanCost_nonneg R S.H0 (zero_le_one.trans hR)) (sq_nonneg k))
      t ell hell hell1 0 m ‖coordinateEquiv.symm.toContinuousLinearMap‖ 1
      (norm_nonneg _) le_rfl (by simp [frequencyFactor]) s).trans_eq (by rw [one_pow]; ring)

end EulerPacketInitial
