module

public import Euler.PacketPrimaryPressureShear
public import Euler.PacketPressureFastBounds
public import Euler.PacketInitializedPressureRemainder
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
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
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open EulerPacketPrimaryPressure

@[expose] public section

/-! The actual finite pressure Hessian is its primary normal tensor plus
a uniform inverse-frequency error. No derivative or remainder estimate
is assumed for a solved field. -/

noncomputable section

namespace EulerPacketTerminalDatum

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerSpatialCutoffs
  EulerTransversePacketProvider EulerPacketCylinderField EulerPacketProfileRecursion
  EulerPacketPointJets EulerPacketTimeProfile EulerParameterWordGevrey
  EulerPacketCoarseMajorant EulerPacketPressure EulerPacketGraphHessian
  EulerGraphPullback EulerTransversePacketPrimary EulerPeriodicProfile
  EulerPacketInverseFlowGevrey EulerPacketPhysicalGevrey EulerGevrey
  EulerLiftedGradientSpace EulerCylinderSobolevSpace
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def initializedPressureHessianCost {D : Data U} {q : ℕ} {R₀ : ℝ}
    (NB : EulerTransversePacketJoin.NormalBudget D q R₀) (R H0 Rc C : ℝ) : ℝ :=
  fastHessianCost (P := period) NB (4*R) (fixedVelocityGradeCost R H0 1)+
    9*C*physicalFixedCost D Rc C (4*R) 1*sobolevEmbeddingConstant period 3*
      (fixedVelocityGradeCost R H0 2+2)

variable (M : EulerMeanPacketProvider.Data) (D : Data U) (hTime : M.T = D.T)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T) (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

theorem initializedAngularPressure_smooth t :
    ContDiff ℝ ∞ (fun z => initializedAngularPressure D τ hτ hτT B δ hδ ξ hs α (t,z)) := by
  have hq := scalar_smooth τ hτ hτT B (initialData D δ hδ (α • ξ) hs) t
  simp [initializedAngularPressure,pressureJet_angle]
  change ContDiff ℝ ∞ (angularDerivative (fun y =>
    scalar τ hτ hτT B (initialData D δ hδ (α • ξ) hs) (t,y)))
  exact angularDerivative_contDiff hq

theorem initializedAngularPressure_second (t : Icc (0 : ℝ) D.T) z :
    angularDerivative (fun w => initializedAngularPressure D τ hτ hτT B δ hδ ξ hs α (t,w)) z =
      coefficient τ hτ hτT B ξ hs α t z.1 * deriv (profile δ) z.2 := by
  simp [initializedAngularPressure,pressureJet_angle]
  change angularDerivative (angularDerivative (fun w =>
    scalar τ hτ hτT B (initialData D δ hδ (α • ξ) hs) (t,w))) z = _
  rw [angularSecond_eq_deriv (scalar_smooth τ hτ hτT B (initialData D δ hδ (α • ξ) hs) t)]
  exact scalar_second_deriv τ hτ hτT B δ hδ ξ hs α t z.1 z.2

variable
  (L : EulerTransversePacketJoin.Budget D τ hτ hτT B (Fin 4) 6)
  (H : Budget L)
  (NB : EulerTransversePacketJoin.NormalBudget D 6 L.R)
  (W : EulerTransversePacketJoin.Budget.GradeGuards (P := period) L NB)
  (LM : EulerMeanPacketProvider.Budget M 6 L.R)
  (WM : EulerMeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (joinedSourceCoefficientData period M D τ hτ hτT B hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hδ1 : δ ≤ 1) (hα : 0 < α) (hR : wordRadius (Fin 4) δ ≤ L.R)
  (WP : Budget.GradeGuards (P := period) H NB (wordCost (Fin 4) 6 δ*‖ξ‖))
  (S : Scales (Icc (0 : ℝ) M.T))
  (hgrowth : timeProfileChange S.growth hTime=α • L.fullProfile)

include H NB W LM WM BC hRc hcost hδ1 hα hR WP hgrowth

theorem initializedPressure_hessian_bound N (hN : 1 ≤ N) k (hk : 4 ≤ k)
    (hbase : tailBase L.R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
    (X Y : Icc (0 : ℝ) D.T → Space → Space)
    (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
    (hXY : ∀ t x, X t (Y t x)=x) (hY : Continuous (Function.uncurry Y))
    (hdet : ∀ t x, (EulerPacketPiola.operatorMatrix (D.F.field t x)).det=1)
    (t : Icc (0 : ℝ) D.T) x :
    ‖fderiv ℝ (gradient (fun y => initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
        (t,(Y t y,k*⟪D.m₀,Y t y⟫_ℝ)))) x -
      (coefficient τ hτ hτT B ξ hs α t (Y t x) *
        deriv (profile δ) (k*⟪D.m₀,Y t x⟫_ℝ)) •
      rankOne ℝ (D.normal.field t (Y t x)) (D.normal.field t (Y t x))‖ ≤
        initializedPressureHessianCost NB L.R S.H0 L.Rc L.C₀/k := by
  have hk0 : 0 < k := by linarith
  have hr0 : 0 ≤ L.R := zero_le_one.trans L.radius_bounds.1
  let AF := initializedAngularPressureField M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth
  let RF := initializedCovectorRemainderField M D hTime τ hτ hτT B δ hδ ξ hs α
    L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k⁻¹
  let a : LiftTangent → ℝ := fun z => initializedAngularPressure D τ hτ hτT B δ hδ ξ hs α (t,z)
  let J : Space → Space →L[ℝ] Space := fun y => D.FInv.field t (Y t y)
  have hYd := continuousInverse_differentiable D X Y hX hXY hY
  have hA := continuousInverse_hasFDerivAt D X Y hX hXY hY
  have hJ : DifferentiableAt ℝ J x :=
    ((D.FInv.smooth t).differentiable (by simp) (Y t x)).comp x (hYd t x)
  have ha : ContDiff ℝ ∞ a := initializedAngularPressure_smooth D τ hτ hτT B δ hδ ξ hs α t
  have hf := fastForce_hasFDerivAt a k hk0.ne' D.m₀ (Y t) J x (hA t x) hJ
    (ha.differentiable (by simp) _)
  have hB : angularDerivative a (graphMap k D.m₀ (Y t x)) =
      coefficient τ hτ hτT B ξ hs α t (Y t x)*
        deriv (profile δ) (k*⟪D.m₀,Y t x⟫_ℝ) :=
    initializedAngularPressure_second D τ hτ hτT B δ hδ ξ hs α t _
  have hn : transportedNormal D.m₀ J x = D.normal.field t (Y t x) := rfl
  simp only [hB, hn] at hf
  calc
    _ = ‖fastHessianRemainder a k D.m₀ (Y t) J x +
        fderiv ℝ (physicalCovector D RF k Y t) x‖ := by
      rw [(show gradient (fun y => initializedPressure M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
      (t,(Y t y,k*⟪D.m₀,Y t y⟫_ℝ))) =
      fastForce a k D.m₀ (Y t) J + physicalCovector D RF k Y t by
          funext y
          exact initializedPressure_gradient_decomposition M D hTime τ hτ hτT B δ hδ ξ hs α
            N k hk0.ne' t (Y t) y (hA t y)),fderiv_add hf.differentiableAt (show DifferentiableAt ℝ (physicalCovector D RF k Y t) x by
                exact ((adjoint.differentiableAt.comp x hJ)).clm_apply (((RF.raw_graph_contDiff t k D.m₀).differentiable (by simp) (Y t x)).comp x (hYd t x))),hf.fderiv]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add (fastHessianRemainder_bound NB
        (initializedAngularPressure D τ hτ hτT B δ hδ ξ hs α) AF (4*L.R)
        (fixedVelocityGradeCost L.R S.H0 1) (by positivity)
        (fixedVelocityGradeCost_nonneg L.R S.H0 hr0 1) (initializedAngularPressure_bound M D hTime τ hτ hτT B δ hδ ξ hs α
            L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth) k hk0 t (Y t) x (hA t x)
        (ha.differentiable (by simp) _)) (physicalCovector_error_bound D RF (4*L.R)
        (fixedVelocityGradeCost L.R S.H0 2+2) (by positivity)
        (by have h := fixedVelocityGradeCost_nonneg L.R S.H0 hr0 2; linarith)
        k (by linarith) (initializedCovectorRemainder_bound M D hTime τ hτ hτT B δ hδ ξ hs α
            L H NB W LM WM BC hRc hcost hδ1 hα hR WP S hgrowth N hN k hk hbase) L.Rc L.C₀ L.Rc_nonneg L.C₀_nonneg hdet L.frame_bound
        X Y hX hYd hXY t x)).trans_eq (by
      unfold initializedPressureHessianCost
      ring))

end EulerPacketTerminalDatum
