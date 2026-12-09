module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Actual differentiation through the oscillating phase graph and a parent
flow. These identities convert the normalized lifted equation into the
ordinary Euler momentum residual of the physical perturbation. -/

noncomputable section

namespace EulerPacketPhysicalTransform

open Set InnerProductSpace ContinuousLinearMap EulerGraphPullback EulerLagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def spaceTimeGraph (k : ℝ) (m : E) : (ℝ × E) →L[ℝ] (ℝ × (E × ℝ)) :=
  (fst ℝ ℝ E).prod ((graphMap k m).comp (snd ℝ ℝ E))

theorem spaceTimeGraph_apply k m (q : ℝ × E) :
    spaceTimeGraph k m q = (q.1,(q.2,k*⟪m,q.2⟫_ℝ)) := rfl

def graphVelocity (κ k : ℝ) (m : E) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (q : ℝ × E) : E :=
  κ • F q (z (spaceTimeGraph k m q))

theorem graphVelocity_hasFDerivAt κ k m
    F z q
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q)) :
    HasFDerivAt (graphVelocity κ k m F z)
      (κ • ((F q).comp (Dz.comp (spaceTimeGraph k m)) +
        DF.flip (z (spaceTimeGraph k m q)))) q :=
  (hF.clm_apply (hz.comp q (spaceTimeGraph k m).hasFDerivAt)).const_smul κ

theorem graphVelocity_fderiv κ k m
    F z q
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q)) v :
    fderiv ℝ (graphVelocity κ k m F z) q v =
      κ • (DF v (z (spaceTimeGraph k m q)) + F q (Dz (spaceTimeGraph k m v))) := by
  rw [(graphVelocity_hasFDerivAt κ k m F z q DF Dz hF hz).fderiv]
  simp [smul_apply,add_apply,comp_apply,flip_apply]
  rw [add_comm]

def inverseCoordinates (Y : ℝ × E → E) (q : ℝ × E) : ℝ × E := (q.1,Y q)

def physicalVelocity (κ k : ℝ) (m : E) (F : ℝ × E → E →L[ℝ] E)
    (z : ℝ × (E × ℝ) → E) (Y : ℝ × E → E) : ℝ × E → E :=
  fun q => graphVelocity κ k m F z (inverseCoordinates Y q)

def physicalPressure (Q : ℝ × E → ℝ) (Y : ℝ × E → E) : ℝ × E → ℝ :=
  fun q => Q (inverseCoordinates Y q)

/-- The physical perturbation is defined by the actual inverse flow. The
normalized lifted equation, rather than a physical PDE hypothesis, forces
its Euler momentum residual to vanish. -/
theorem physical_euler_momentum
    κ k (hκ : k*κ=1) m
    F z
    u p Q (X Y : ℝ × E → E)
    t x (A : E ≃L[ℝ] E)
    (DF : (ℝ × E) →L[ℝ] (E →L[ℝ] E)) (Dz : (ℝ × (E × ℝ)) →L[ℝ] E)
    (Du : (ℝ × E) →L[ℝ] E) P
    (hleft : ∀ s y, Y (s,X (s,y)) = y)
    (hY : DifferentiableAt ℝ (inverseCoordinates Y) (t,X (t,x)))
    (hXtime : HasDerivAt (fun s => X (s,x)) (u (t,X (t,x))) t)
    (hXspace : HasFDerivAt (fun y => X (t,y)) A.toContinuousLinearMap x)
    (hF : HasFDerivAt F DF (t,x)) (hz : HasFDerivAt z Dz (spaceTimeGraph k m (t,x)))
    (hA : F (t,x) = A.toContinuousLinearMap)
    (hu : HasFDerivAt u Du (t,X (t,x)))
    (hp : DifferentiableAt ℝ (fun y => p (t,y)) (X (t,x)))
    (hQ : DifferentiableAt ℝ (fun y => Q (t,y)) x)
    (hstrain : ∀ v, Du (0,v) = DF (1,0) (A.symm v))
    (hQgradient : gradient (fun y => Q (t,y)) x = κ • P)
    (hparent : momentumResidual u p (t,X (t,x)) = 0)
    (hlift : Dz (1,(0,0)) +
      (2 : ℝ) • A.symm (DF (1,0) (z (spaceTimeGraph k m (t,x)))) +
      Dz (0,(κ • z (spaceTimeGraph k m (t,x)),⟪m,z (spaceTimeGraph k m (t,x))⟫_ℝ)) +
      κ • A.symm (DF (0,z (spaceTimeGraph k m (t,x))) (z (spaceTimeGraph k m (t,x)))) +
      A.symm (A.symm.toContinuousLinearMap.adjoint P) = 0) :
    momentumResidual (fun q => u q+physicalVelocity κ k m F z Y q)
      (fun q => p q+physicalPressure Q Y q) (t,X (t,x)) = 0 := by
  let G := graphVelocity κ k m F z
  have hG := graphVelocity_hasFDerivAt κ k m F z (t,x) DF Dz hF hz
  have hw : DifferentiableAt ℝ (physicalVelocity κ k m F z Y) (t,X (t,x)) := by
    apply DifferentiableAt.comp _ _ hY
    rw [(show inverseCoordinates Y (t,X (t,x)) = (t,x) by simp only [inverseCoordinates,hleft])]
    exact hG.differentiableAt
  have hq : DifferentiableAt ℝ (fun y => physicalPressure Q Y (t,y)) (X (t,x)) := by
    have hy := hY.snd.comp (X (t,x)) (hasFDerivAt_prodMk_right t (X (t,x))).differentiableAt
    change DifferentiableAt ℝ (fun y => Y (t,y)) (X (t,x)) at hy
    change DifferentiableAt ℝ (fun y => Q (t,Y (t,y))) (X (t,x))
    have hD := (show DifferentiableAt ℝ (fun y => Q (t,y)) (Y (t,X (t,x))) by
        rw [hleft]
        exact hQ).comp (X (t,x)) hy
    exact hD
  have hC := (fun (u w : ℝ × E → E) (p q : ℝ × E → ℝ)
      (X G : ℝ × E → E) Q t x
      A (Du Dw DG : (ℝ × E) →L[ℝ] E)
      (hXtime : HasDerivAt (fun s => X (s,x)) (u (t,X (t,x))) t)
      (hXspace : HasFDerivAt (fun y => X (t,y)) A.toContinuousLinearMap x)
      (hu : HasFDerivAt u Du (t,X (t,x))) (hw : HasFDerivAt w Dw (t,X (t,x)))
      (hG : HasFDerivAt G DG (t,x))
      (hp : DifferentiableAt ℝ (fun y => p (t,y)) (X (t,x)))
      (hq : DifferentiableAt ℝ (fun y => q (t,y)) (X (t,x)))
      (hwX : ∀ s y, w (s,X (s,y)) = G (s,y))
      (hqX : ∀ y, q (t,X (t,y)) = Q (t,y))
      (hparent : momentumResidual u p (t,X (t,x)) = 0) ↦ show momentumResidual (fun y => u y+w y) (fun y => p y+q y) (t,X (t,x)) =
        DG (1,0) + Du (0,G (t,x)) + DG (0,A.symm (G (t,x))) +
          A.symm.toContinuousLinearMap.adjoint (gradient (fun y => Q (t,y)) x) by
      have hB := hw.comp x ((hasFDerivAt_const t x).prodMk hXspace)
      change HasFDerivAt (fun y => w (t,X (t,y))) _ x at hB
      rw [(funext (hwX t) : (fun y => w (t,X (t,y))) = fun y => G (t,y))] at hB
      rw [euler_perturbation_along_flow u w p q (fun s => X (s,x)) t Du Dw (DG (1,0))
        hXtime hu hw (show HasDerivAt (fun s => w (s,X (s,x))) (DG (1,0)) t by
            rw [(funext (hwX · x) : (fun s => w (s,X (s,x))) = fun s => G (s,x))]
            exact hG.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))) hp hq hparent,hwX t x,(show Dw (0,G (t,x)) = DG (0,A.symm (G (t,x))) by
            simpa only [comp_apply,prod_apply,zero_apply,ContinuousLinearEquiv.coe_coe,
              ContinuousLinearEquiv.apply_symm_apply,inr_apply] using (congrArg (fun L => L (A.symm (G (t,x)))) (hB.unique (hG.comp x (hasFDerivAt_prodMk_right t x))))),(show gradient (fun y => q (t,y)) (X (t,x)) =
          A.symm.toContinuousLinearMap.adjoint (gradient (fun y => Q (t,y)) x) by
            simpa only [Function.comp_def,(funext hqX : (fun y => q (t,X (t,y))) = fun y => Q (t,y))] using (gradient_pullback_inverse (fun y => q (t,y)) (fun y => X (t,y)) A x hXspace hq))]) u (physicalVelocity κ k m F z Y) p
    (physicalPressure Q Y) X G Q t x A Du (fderiv ℝ (physicalVelocity κ k m F z Y) (t,X (t,x)))
    (fderiv ℝ G (t,x)) hXtime hXspace hu hw.hasFDerivAt hG.differentiableAt.hasFDerivAt hp hq
    (fun s y => by simp only [physicalVelocity,inverseCoordinates,hleft]; rfl)
    (fun y => by simp only [physicalPressure,inverseCoordinates,hleft]) hparent
  rw [hstrain,hQgradient] at hC
  have he := (fun (κ k : ℝ) (hκ : k*κ=1) m
      F z q
      DF Dz
      (hF : HasFDerivAt F DF q) (hz : HasFDerivAt z Dz (spaceTimeGraph k m q))
      (A : E ≃L[ℝ] E) (hA : F q = A.toContinuousLinearMap) p ↦ show fderiv ℝ (graphVelocity κ k m F z) q (1,0) +
        DF (1,0) (A.symm (graphVelocity κ k m F z q)) +
        fderiv ℝ (graphVelocity κ k m F z) q (0,A.symm (graphVelocity κ k m F z q)) +
        A.symm.toContinuousLinearMap.adjoint (κ • p) =
      κ • A (Dz (1,(0,0)) +
        (2 : ℝ) • A.symm (DF (1,0) (z (spaceTimeGraph k m q))) +
        Dz (0,(κ • z (spaceTimeGraph k m q),⟪m,z (spaceTimeGraph k m q)⟫_ℝ)) +
        κ • A.symm (DF (0,z (spaceTimeGraph k m q)) (z (spaceTimeGraph k m q))) +
        A.symm (A.symm.toContinuousLinearMap.adjoint p)) by
      rw [(show A.symm (graphVelocity κ k m F z q) = κ • z (spaceTimeGraph k m q) by
          simp only [graphVelocity,hA,map_smul,ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply]),graphVelocity_fderiv κ k m F z q DF Dz hF hz,
        graphVelocity_fderiv κ k m F z q DF Dz hF hz,(show spaceTimeGraph k m (1,0) = (1,(0,0)) by simp only [spaceTimeGraph_apply,inner_zero_right,mul_zero]),(show spaceTimeGraph k m (0,κ • z (spaceTimeGraph k m q)) =
          (0,(κ • z (spaceTimeGraph k m q),⟪m,z (spaceTimeGraph k m q)⟫_ℝ)) by simp only [spaceTimeGraph_apply,real_inner_smul_right,← mul_assoc,hκ,one_mul]),(show ((0 : ℝ),κ • z (spaceTimeGraph k m q)) = κ • (0,z (spaceTimeGraph k m q)) by simp only [Prod.smul_mk,smul_zero])]
      simp only [hA,map_smul,smul_apply,map_add,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      module) κ k hκ m F z (t,x) DF Dz hF hz A hA P
  simp only [hlift, map_zero, smul_zero] at he
  exact hC.trans he

end EulerPacketPhysicalTransform
