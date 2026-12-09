module

public import Euler.PacketGraphFlowExplicitBounds
public import Euler.PacketInitializedFlowAndShear
public import Euler.PacketInitializedOutputCosts
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open EulerPacketInitializedOutputCost

@[expose] public section

/-! A single polynomial comparison gives the actual canonical correction,
the physical shear and pressure errors, and the three flow fields. Only
the displayed numerical frequency margins are independent extra guards. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set InnerProductSpace EulerSmoothLimit EulerSpatialCutoffs
  EulerTransversePacketProvider EulerPacketCylinderField EulerPacketProfileRecursion
  EulerPacketTimeProfile EulerPacketCoarseMajorant EulerPacketCorrectionConstants
  EulerPacketCorrectionScalar EulerPacketSourceFrequency EulerAllOrderDriftCorrection
  EulerLiftedGradientSpace EulerGraphInvariantFlow EulerPhysicalGraphFlowBounds
  EulerPacketGraphFlowFrequency EulerPacketPrimaryFactorization EulerPacketInverseFlowGevrey
  EulerGevrey EulerGraphPressurePotential EulerPeriodicProfile EulerSobolevGevreyOperators
  EulerLpTranslation.SmoothL2Field
open scoped ContDiff

variable (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T=D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : EulerMeanPacketProvider.Budget M 6 Rm)
  (Cagree : SourceCoefficientAgreement M D)
  (W : ℝ)
  (hW : EulerPacketRadiusPolynomial.RadiusPrimitives LM L NB
    (joinedCoefficientBudget period M D hTime τ hτ hτT B NB) δ ξ W)
  (hprofile : ∀ t, α*L.fullProfile t ≤ W)
  (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
  (hfrequency : uniformConstant*
    W^uniformPower ≤ smallPower k)
  (hdelta : delta (expansion k) ≤ k^(-(3 : ℝ)))
  (hroot : 16 ≤ k^(1/4 : ℝ))
  (htrace : max 71 (Real.sqrt (2/period+2*period)) ≤ k^(1/24 : ℝ))
  (X Y : Icc (0 : ℝ) D.T → Space → Space)
  (hXs : ∀ t, ContDiff ℝ ∞ (X t))
  (hF : ∀ t x, fderiv ℝ (X t) x = D.F.field t x)
  (hXY : ∀ t x, X t (Y t x)=x) (hY : Continuous (Function.uncurry Y))
  (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1)

include hδ1 hα L NB LM hW hprofile hX hlog hfrequency hdelta hroot htrace hXs hF hXY hY hdet

theorem initialized_uniform_flow_and_shear :
    ∃ (hn : 1 ≤ truncation k)
      (Q : Budget period D.T_pos
        (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree
          (truncation k) hn k hk))
      (G : EulerPhysicalGraphFlowBounds.Data period D.T),
      Q.delta=delta (expansion k) ∧
      Q.initialRadius=initialRadius
        (initializedRadius LM L NB (joinedCoefficientBudget period M D hTime τ hτ hτT B NB) δ ξ)
        (L.correctionCoefficients NB period).M (L.correctionCoefficients NB period).Rc ∧
      G.A = Q.liftedPacketCoefficient period
        (initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k) ∧
      G.A₁ = Q.liftedPacketDerivativeCoefficient period
        (initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k) ∧
      (∀ t z, graphConstraint k D.m₀ (G.A.field t z)=0) ∧
      (∀ (s n : ℕ), n+6 ≤ s → ∀ t,
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.fieldTower period).realization s t) ≤
          EulerPacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.pressureTower period).realization s t) ≤
          EulerPacketInitializedCost.weightSize W*delta (expansion k) ∧
        weightedNorm period 6 n (Q.initialRadius/4) ((Q.timeDerivativeTower period).realization s t) ≤
          EulerPacketInitializedCost.weightSize W*delta (expansion k)) ∧
      (∀ (t : Icc (0 : ℝ) D.T) (x : Space),
        ‖fderiv ℝ (initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t)) x -
          (α*deriv (profile δ) (k*⟪D.m₀,Y t x⟫_ℝ)) •
            rankOne ℝ (canonicalVelocity τ hτ hτT B ξ hs t (Y t x)) (D.normal.field t (Y t x))‖ ≤
          k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (gradient (initializedExactPhysicalPressure M D hTime τ hτ hτT B δ hδ ξ hs α
          Cagree (truncation k) hn k hk Q t (Y t))) x -
          (EulerPacketPrimaryPressure.coefficient τ hτ hτT B ξ hs α t (Y t x) *
            deriv (profile δ) (k*⟪D.m₀,Y t x⟫_ℝ)) •
          rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤ k^(-(1/4 : ℝ))) ∧
      (∀ (ell : ℝ) (hell : 0 < ell), ell ≤ 1 → ∀ t,
        (G.displacementField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.velocityField k D.m₀ ell hell t).HasJetBound
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        (G.accelerationFieldL2 k D.m₀ ell hell t).HasJetBound
          (k^(1/4 : ℝ)) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.displacementField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ)) ∧
        HasSupBound (G.velocityField k D.m₀ ell hell t).field
          (k^(-(1/4 : ℝ))) (ell⁻¹*k^(5/4 : ℝ))) := by
  classical
  let BC := joinedCoefficientBudget period M D hTime τ hτ hτT B NB
  let L' := initializedJoinedBudget LM L NB BC δ ξ
  let H' := initializedPrimaryBudget LM L NB BC δ ξ
  let N' := initializedNormalBudget LM L NB BC δ ξ
  let M' := initializedMeanBudget LM L NB BC δ ξ
  have guards := initializedRadius_guards LM L NB BC δ ξ
  have wj := guards.1
  have wm := guards.2.1
  have wp := guards.2.2.1
  have hA := guards.2.2.2.1
  have hI := guards.2.2.2.2.1
  have hrc := guards.2.2.2.2.2
  let S := Scales.ofTimeProfile L.fullProfile L.fullProfile_pos hTime.symm α hα
  have hC : timeProfileChange S.growth hTime=α • L'.fullProfile :=
    Scales.ofTimeProfile_growth L.fullProfile L.fullProfile_pos hTime.symm α hα
  have hH0 : S.H0 ≤ W := Scales.ofTimeProfile_H0_le L.fullProfile L.fullProfile_pos
    hTime.symm α hα W hW.one hprofile
  have hW0 := zero_le_one.trans hW.one
  have hD := (envelope_bound W hW.one).trans hfrequency
  have hR := (envelope_components W hW0).1.trans hD
  have hG := (envelope_components W hW0).2.trans hD
  have costs := actual_output_costs LM L NB BC δ ξ
    W S.H0 hδ hW S.H0_pos.le hH0
  let Q := initializedUniformBudget M D hTime τ hτ hτT B δ hδ hδ1 ξ hs α hα
    L NB LM Cagree W hW hprofile k hk hX hlog hR X hXs hF hdet
  let Cw := EulerPacketInitializedCost.weightSize W
  let ρ0 := Q.initialRadius
  have hρ : 0 < ρ0 := Q.radius_pos
  have hCw : 0 < Cw := EulerPacketInitializedCost.weightSize_pos W hW0
  have hB := initializedUniformBudget_weighted M D hTime τ hτ hτT B δ hδ hδ1 ξ hs α hα
    L NB LM Cagree W hW hprofile k hk hX hlog hR X hXs hF hdet
  let C0 := velocity L'.R S.H0 BC.multiplierCost
  let Cn := normal L'.R S.H0 BC.multiplierCost
  let Ch := 6*N'.blockAmplitude*
    (fixedVelocityGradeCost L'.R S.H0 1+fixedVelocityGradeCost L'.R S.H0 2+1)
  let Rf := physicalInputRadius (4*L'.R) (4*L'.R) (ρ0/4)
  let Av := liftedInputConstant period*(C0+Cn)
  let Ev := 2*liftedInputConstant period*Cw
  let At := 2*liftedInputConstant period*(Ch+Cw)
  let Kerr := weightedPhysicalGradientCost D period L.Rc L.C₀ (ρ0/4) Cw
  let Kv := initializedGlobalShearCost L'.R S.H0 N'.C
  let Kp := initializedPressureHessianCost N' L'.R S.H0 L'.Rc L'.C₀
  have hL : Rf ≤ smallPower k := costs.2.1.trans hG
  have hK : Kerr ≤ smallPower k := costs.2.2.2.2.2.1.trans hG
  have hk1 : 1 ≤ k := by linarith
  have hn := (truncation_bounds k hk1).1
  have hQ : D.T ≤ smallPower k := hW.total_time.trans
    (Real.one_le_rpow hk1 (by norm_num [theta]))
  have hRv : 0 ≤ 4*L'.R := by have := L'.radius_bounds.1; linarith
  have hρ' : 0 < ρ0/4 := by positivity
  have hP := liftedAmplitude_small_of_costs Av Ev Rf D.T k hk1 ((liftedInputRadius_pos (4*L'.R) (ρ0/4) hRv hρ').trans_le (le_max_left _ _) : 0 < Rf).le D.T_pos.le
    (costs.2.2.1.trans hG : Av ≤ smallPower k) (costs.2.2.2.1.trans hG : Ev ≤ smallPower k) hL hQ hdelta hroot
  have hH : tailBase L'.R S.H0 BC.termCost (truncation k) ≤ k^(1/100 : ℝ) :=
    tailBase_frequency L'.R S.H0 BC.termCost k BC.termCost_nonneg hk1 ((EulerPacketInitializedCost.initialized_five_costs_bound LM L NB BC δ ξ
        W S.H0 hδ hW S.H0_pos.le hH0).1.trans hR)
  let V := initializedNormalizedField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k
  let Vt := initializedNormalizedDerivativeField M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k
  have he (n : ℕ) (t : Icc (0 : ℝ) D.T) : weightedNorm period 6 n (ρ0/4)
      ((Q.fieldTower period).realization (n+6) t) ≤ Cw*delta (expansion k) :=
    (hB (n+6) n le_rfl t).1
  have hS : physicalInputSize period k C0 Cn (Cw*delta (expansion k)) = liftedAmplitude Av Ev k := by
    dsimp [physicalInputSize,liftedAmplitude,Av,Ev]
    ring
  let G := Q.physicalFlowData period V Vt rfl
    (initializedNormalizedField_time M D hTime τ hτ hτT B δ hδ ξ hs α (truncation k) k)
    k (4*L'.R) (4*L'.R) (ρ0/4) C0 Cn Ch (Cw*delta (expansion k)) Cw
    hk1 rfl D.m₀_unit.le hRv hRv hρ' (velocity_nonneg L'.R S.H0 BC.multiplierCost
        (zero_le_one.trans L'.radius_bounds.1) BC.multiplierCost_nonneg : 0 ≤ C0) (normal_nonneg L'.R S.H0 BC.multiplierCost
        (zero_le_one.trans L'.radius_bounds.1) BC.multiplierCost_nonneg : 0 ≤ Cn) (show 0 ≤ Ch by
        have hN := N'.blockAmplitude_nonneg
        have h₁ := fixedVelocityGradeCost_nonneg L'.R S.H0 (zero_le_one.trans L'.radius_bounds.1) 1
        have h₂ := fixedVelocityGradeCost_nonneg L'.R S.H0 (zero_le_one.trans L'.radius_bounds.1) 2
        dsimp [Ch]
        positivity)
    (mul_nonneg hCw.le (delta_pos _).le) hCw.le (initializedNormalizedField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
        L' H' N' wj M' wm BC hrc hI hδ1 hα hA wp S hC (truncation k) hn k hk hH) (initializedNormalizedField_normal_bound M D hTime τ hτ hτT B δ hδ ξ hs α
        L' H' N' wj M' wm BC hrc hI hδ1 hα hA wp S hC (truncation k) hn k hk hH) (initializedNormalizedDerivativeField_bound M D hTime τ hτ hτT B δ hδ ξ hs α
        L' H' N' wj M' wm BC hrc hI hδ1 hα hA wp S hC (truncation k) hn k hk hH) he (fun n t ↦ (((hB (n+6) n le_rfl t).2.2).trans
        ((mul_le_mul_of_nonneg_left (delta_le_one _) hCw.le).trans_eq (mul_one _)) : weightedNorm period 6 n (ρ0/4)
      ((Q.timeDerivativeTower period).realization (n+6) t) ≤ Cw))
    (by change physicalInputSize period k C0 Cn (Cw*delta (expansion k))*Rf*D.T ≤ 1/8
        rw [hS]
        exact hP.2)
  have hGB : G.B ≤ 2*k^(-(1/2 : ℝ)) := by
    change physicalInputSize period k C0 Cn (Cw*delta (expansion k)) ≤ _
    rw [hS]
    exact hP.1
  have hM := data_field_bounds_explicit period D.T G k rfl rfl rfl hk1 htrace hroot
    hGB hL (costs.2.2.2.2.1.trans hG : At ≤ smallPower k) hQ D.m₀ D.m₀_unit
  have hT := data_sup_bounds_explicit period D.T G k hk1 ((le_max_left _ _).trans htrace)
    hroot hGB hL hQ D.m₀ D.m₀_unit
  have hXd : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x := by
    intro t x
    rw [← hF t x]
    exact ((hXs t).differentiable (by simp) x).hasFDerivAt
  have hE (t : Icc (0 : ℝ) D.T) (x : Space) :=
    Q.physical_gradient_hessian_of_weighted D period X Y hXd hXY hY hdet
      L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg L.frame_bound k (ρ0/4) Cw (delta (expansion k))
      hk1 rfl rfl hρ' hCw.le (delta_pos _).le he (fun n t ↦ ((hB (n+6) n le_rfl t).2.1 : weightedNorm period 6 n (ρ0/4)
      ((Q.pressureTower period).realization (n+6) t) ≤ Cw*delta (expansion k))) t x
  have hO : 2 ≤ k^(1/4 : ℝ) := by linarith
  refine ⟨hn,Q,G,rfl,rfl,rfl,rfl,?_,hB,?_,?_⟩
  · intro t z
    change graphConstraint k D.m₀
      (EulerMetricTransport.transportDirection k⁻¹ D.m₀ ((Q.packetCoefficient period V).field t z))=0
    exact graphConstraint_transport k k⁻¹ (mul_inv_cancel₀ (show 0 < k by linarith).ne') D.m₀ _
  · intro t x
    constructor
    · have h := initializedExactPhysicalVelocity_global_gradient_error M D hTime τ hτ hτT B δ hδ ξ hs α
        L' H' N' wj M' wm BC hrc hI hδ1 hα hA wp S hC
        Cagree (truncation k) hn k hk Q hH t (Y t) x ((continuousInverse_hasFDerivAt D X Y hXd hXY hY) t x)
      exact (h.trans (add_le_add le_rfl (hE t x).1)).trans (physical_error_le_inverse_quarter Kv Kerr k hk1 (costs.2.2.2.2.2.2.1.trans hG : Kv ≤ smallPower k) hK hdelta hO)
    · have h := initializedExactPhysicalPressure_hessian_error M D hTime τ hτ hτT B δ hδ ξ hs α
        Cagree (truncation k) hn k hk Q X Y hXd hXY hY L' H' N' wj M' wm BC hrc hI
        hδ1 hα hA wp S hC hH hdet t x
      exact (h.trans (add_le_add le_rfl (hE t x).2)).trans (physical_error_le_inverse_quarter Kp Kerr k hk1 (costs.2.2.2.2.2.2.2.trans hG : Kp ≤ smallPower k) hK hdelta hO)
  · intro ell hell hJ t
    exact ⟨(hM ell hell hJ t).1,(hM ell hell hJ t).2.1,
      (hM ell hell hJ t).2.2,(hT ell hell hJ t).1,(hT ell hell hJ t).2⟩

end EulerPacketTerminalDatum
