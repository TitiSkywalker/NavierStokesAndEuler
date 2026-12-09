module

public import Euler.PacketMatrixNormalization
public import Euler.PacketInitializedRadius
public import Euler.PacketSourceFrequency
public import Euler.PacketInitializedResidualEquation
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open EulerTransversePacketJoin

@[expose] public section

/-! The actual derivative of the initialized normalized approximation
has a source-dependent Gevrey bound uniform in the truncation frequency.
The time derivative of the inverse deformation is included explicitly. -/

noncomputable section


namespace EulerPacketTerminalDatum

open Set Filter EulerSmoothLimit EulerSpatialCutoffs EulerTransversePacketProvider
  EulerPacketCylinderField EulerPacketProfileRecursion EulerPacketTimeProfile
  EulerPacketCoarseMajorant EulerPacketSourceFrequency EulerParameterWordGevrey
  EulerPacketCoordinates EulerPacketCorrectionCoefficients
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

def initializedNormalizedDerivativeField (N : ℕ) (k : ℝ) :=
  coordinateTimeField D
    (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
    (initializedVelocityDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹) k

theorem initializedNormalizedField_time N k :
    TimeDerivative D.T_pos.le
      (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k)
      (initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k) := by
  intro t
  change HasDerivWithinAt
    (EulerVolterraConvolution.extendPath D.T D.T_pos.le
      (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α N k).path) _ _ _
  rw [initializedNormalizedField_path_eq M D hTime τ hτ hτT B δ hδ ξ hs α N k]
  exact (coordinateField_time D
      (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
      (initializedVelocityDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹) k
      (initializedVelocityField_time M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)) t

variable
  (L : Budget D τ hτ hτT B (Fin 4) 6)
  (H : EulerTransversePacketPrimary.Budget L)
  (NB : NormalBudget D 6 L.R)
  (W : Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : EulerTransversePacketPrimary.Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth

theorem initializedNormalizedDerivativeField_bound N (hN : 1 ≤ N) k (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ)) :
    (initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k).WordBound
      6 (4*L.R) (6*NB.blockAmplitude*
        (fixedVelocityGradeCost L.R S.H0 1+fixedVelocityGradeCost L.R S.H0 2+1)) 0 := by
  let G : ∀ i, i ≤ N → ProfileRegularity period M.T M.T_pos.le D.support
      (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α i) :=
    fun i _ => initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S L.R i :=
    fun i _ hi => initialized_profile_budgets M D hTime τ hτ hτT B δ hδ ξ hs α
      L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth i hi
  have hD : initializedProfiles M D τ hτ hτT B δ hδ ξ hs α 0 = 0 := profiles_zero _ _
  have hk0 : 0 ≤ k := by linarith
  have hA : k⁻¹*tailBase L.R S.H0 BC.termCost N ≤ 1/2 := by grind [div_eq_mul_inv, mul_comm, EulerPacketTailBound.grade_ratio_le_half]
  have hKR : sobolevCoefficientRadius (Fin 4) NB.coefficientRadius ≤ 4*L.R :=
    NB.radius.trans (by have := L.radius_bounds.1; linarith)
  have hB := fixedVelocityGradeCost_nonneg L.R S.H0 (zero_le_one.trans L.radius_bounds.1) 1
  have hC := fixedVelocityGradeCost_nonneg L.R S.H0 (zero_le_one.trans L.radius_bounds.1) 2
  convert ((((inverseTimeCoefficient D).normalized_approximation_bound
        (initializedVelocityField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
        NB.coefficientRadius NB.coefficientAmplitude NB.coefficient_bounds.1 NB.coefficient_bounds.2.1
        (fun n a => (NB.coefficient_bounds.2.2 n a).2.1) ((ProfileRegularity.velocity_bound M.T_pos G hG L.radius_bounds.1 hD hN
            BC.termCost BC.one_le_termCost k⁻¹ (inv_nonneg.2 hk0) hA).changeTime hTime)
        (by have := L.radius_bounds.1; linarith) hKR hk
        (tailBase_nonneg L.R S.H0 BC.termCost BC.termCost_nonneg N) hbase hB hC).add ((inverseCoefficient D).normalized_approximation_bound
        (initializedVelocityDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k⁻¹)
        NB.coefficientRadius NB.coefficientAmplitude NB.coefficient_bounds.1 NB.coefficient_bounds.2.1
        (fun n a => (NB.coefficient_bounds.2.2 n a).1) ((ProfileRegularity.velocityDerivative_bound M.T_pos G hG L.radius_bounds.1 hD hN
            BC.termCost BC.one_le_termCost k⁻¹ (inv_nonneg.2 hk0) hA).changeTime hTime)
        (by have := L.radius_bounds.1; linarith) hKR hk
        (tailBase_nonneg L.R S.H0 BC.termCost BC.termCost_nonneg N) hbase hB hC)).of_raw_eq
      (initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α N k)
      (fun _ _ _ => smul_add _ _ _)) using 1
  dsimp [NormalBudget.blockAmplitude]
  ring

end EulerPacketTerminalDatum
