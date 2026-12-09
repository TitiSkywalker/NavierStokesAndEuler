module

public import Euler.ParameterSobolevFiniteSum
public import Euler.CylinderTimeGradient
public import Euler.CylinderPathBilinear
public import Euler.CylinderPathDerivativeProduct
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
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

@[expose] public section

/-! Literal spatial advection of smooth continuous cylinder paths, with unchanged word radius. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderSobolev
  EulerParameterWordGevrey EulerGevrey EulerMetricTransport EulerLiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))

/-- The actual path representing p·∇q, where the derivative is spatial and the angle is retained. -/
def advectionPath : C(K,LiftL2 P) :=
  ∑ i, scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ

theorem advectionPath_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (advectionPath P p q hp hq)) := by
  simp [advectionPath, map_sum]
  exact ContDiff.sum (fun i _ =>
    scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ)

theorem advectionPath_ae t :
    (advectionPath P p q hp hq t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => fieldFDeriv P (pointField P q hq t) x (pointField P p hp t x,0) := by
  let r := fun i =>
    scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ
  have hs := Lp.coeFn_fun_finsetSum (univ : Finset (Fin 3)) (r · t)
  filter_upwards [hs,(Filter.eventually_all.2 (fun i ↦ show (r i t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => component i (pointField P p hp t x) •
        fieldFDeriv P (pointField P q hq t) x (standardDirection i.succ) by
      filter_upwards [pointField_ae P (r i)
        (scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ) t]
        with x hx
      exact hx.trans (pointField_scalarDerivativeProductPath P (component i) (component_norm i)
        p q hp hq i.succ t x)))] with x hs hx
  change (∑ i, r i t) x = _
  rw [hs]
  exact (sum_congr rfl (fun i _ => hx i)).trans
    ((fun (D : LiftTangent →L[ℝ] Space) u ↦ show (∑ i, component i u • D (standardDirection i.succ)) = D (u,0) by
        simpa only [map_sum, map_smul] using congrArg D ((show (∑ i, component i u • standardDirection i.succ) = (u,0) by
            simpa only [map_sum, map_smul, standardDirection_succ, basisVector, inl_apply] using (congrArg (inl ℝ Space ℝ) (sum_components u))))) _ (pointField P p hp t x))

theorem pointField_advectionPath t x :
    pointField P (advectionPath P p q hp hq) (advectionPath_orbit P p q hp hq) t x =
      fieldFDeriv P (pointField P q hq t) x (pointField P p hp t x,0) := congrFun (Measure.eq_of_ae_eq
      ((pointField_ae P _ (advectionPath_orbit P p q hp hq) t).symm.trans
        (advectionPath_ae P p q hp hq t))
      (smoothField_continuous P _ (pointField_smooth P _ _ t))
      (((pointField_fderiv_joint_continuous P q hq).comp
          ((continuous_const : Continuous (fun _ : LiftDomain P => t)).prodMk continuous_id)).clm_apply ((smoothField_continuous P _ (pointField_smooth P p hp t)).prodMk continuous_const))) x

/-- Actual H6 word blocks for spatial advection consume just one derivative shift. -/
theorem advectionPath_majorant R A C (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    d e a
    (hb : ∀ n, block standardDirection 6 (fun b => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b => pathTranslate P b q) n a ≤
      C*majorant R e n) n :
    block standardDirection 6 (fun b => pathTranslate P b (advectionPath P p q hp hq)) n a ≤
      (9*productBlockConstant P*A*C)*majorant R (d+e+1) n := by
  let f := fun i => fun b => pathTranslate P b
    (scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ)
  rw [(show (fun b => pathTranslate P b (advectionPath P p q hp hq)) =
      ∑ i, f i by
      funext b
      simp [advectionPath, map_sum, f, Finset.sum_apply])]
  exact (block_finset_sum_le standardDirection 6 univ f
      (fun i _ => scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ) n a).trans ((sum_le_sum (fun i _ => scalarDerivativeProductPath_majorant P
    (component i) (component_norm i) p q hp hq i.succ R A C hR hA hC d e a hb hc n)).trans_eq
      (by simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring))

end EulerCylinderPathProduct
