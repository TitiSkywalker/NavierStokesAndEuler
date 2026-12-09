module

public import Euler.FieldTowerGraphGevrey
public import Euler.OrdinaryCauchyInterpolation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf
public import Euler.LpFiniteTensorReconstruction

@[expose] public section

/-! An actual ordinary L² path with coherent Sobolev realizations has
genuine smooth spatial representatives and continuous L² tensor jets.
The unit-cylinder lift is only a realization in an already complete
Sobolev space; the resulting ordinary field equals the prescribed L²
path. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanOrdinaryLift
  EulerMeanSmoothRepresentative EulerSmoothFieldSobolevTime EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerMetricTransport EulerLpFiniteTensor
open scoped ContDiff Topology

local instance instFactLtRealOfNat_euler_OrdinarySobolevTower : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

structure SobolevTower (T : ℝ) where
  field : C(Icc (0 : ℝ) T,L2)
  realization : ∀ q, C(Icc (0 : ℝ) T,SobolevSpace 1 q)
  value_eq : ∀ q t, value 1 (realization q t)=ordinaryLift (field t)

namespace SobolevTower

variable {T : ℝ} (A : SobolevTower T)

def cylinder : EulerAllOrderCorrectionData.FieldTower 1 T where
  field := ordinaryLift.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T) A.field
  realization := A.realization
  value_eq := A.value_eq

def smoothField (t : Icc (0 : ℝ) T) : SmoothL2Field Space := A.cylinder.zeroGraphField t

theorem smoothField_toLp t : (A.smoothField t).toLp=A.field t := by
  obtain ⟨f,hf,hfa⟩ := exists_smooth_of_lift (A.field t) (A.cylinder.pointField t)
    (A.cylinder.pointField_smooth t) (A.cylinder.pointField_ae t : (ordinaryLift (A.field t) : LiftDomain 1 → Space) =ᵐ[liftMeasure 1]
      A.cylinder.pointField t)
  apply Lp.ext
  have hv' : (A.smoothField t).field=ᵐ[volume] f := Eventually.of_forall (congrFun (show (A.smoothField t).field=f by
      funext x
      change (A.cylinder.zeroGraphField t).field x=f x
      rw [EulerAllOrderCorrectionData.FieldTower.zeroGraphField_apply,(A.cylinder.pointField_unique t (fun x => f x.1)
          (hf.continuous.comp continuous_fst) ((ordinaryLift_ae (A.field t)).trans (ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae hfa) : (ordinaryLift (A.field t) : LiftDomain 1 → Space) =ᵐ[liftMeasure 1]
            (fun x => f x.1)))]
      rfl))
  exact (A.smoothField t).toLp_ae.trans (hv'.trans hfa.symm)

theorem smoothField_jet_continuous n :
    Continuous (fun t => (A.smoothField t).jetLp n) := A.cylinder.zeroGraphField_jetLp_continuous n

theorem smoothField_realization q t :
    ordinarySobolev q (A.smoothField t).toLp (A.smoothField t).translation_contDiff=A.realization q t := by
  apply value_injective 1
  erw [ordinarySobolev_value,A.smoothField_toLp,A.value_eq]

end SobolevTower

def ordinaryTensorOperator (q : ℕ) :
    SobolevSpace 1 q →L[ℝ] Lp (Space [×q]→L[ℝ] Space) 2 (volume : Measure Space) :=
  (tensorLpReassembly (V := Space) (volume : Measure Space) q).comp
    (ContinuousLinearMap.pi (fun w => ordinaryWordOperator w))

theorem ordinaryTensorOperator_apply (A : SmoothL2Field Space) q :
    ordinaryTensorOperator q (ordinarySobolev q A.toLp A.translation_contDiff)=A.jetLp q := by
  rw [(show ordinaryTensorOperator q (ordinarySobolev q A.toLp A.translation_contDiff)=
      tensorLpReassembly (volume : Measure Space) q (fun w => (wordField A w).toLp) by
      unfold ordinaryTensorOperator
      simp only [comp_apply]
      congr 1
      funext w
      exact ordinaryWordOperator_apply A w)]
  apply Lp.ext
  apply (tensorLpReassembly_eq_ae (volume : Measure Space) q
    (fun w => (wordField A w).toLp) (iteratedFDeriv ℝ q A.field) ?_).trans
    (A.jetLp_ae q).symm
  intro w
  filter_upwards [(wordField A w).toLp_ae] with x hx
  rw [hx,wordField_field]
  rfl

theorem SobolevTower.tensorOperator_realization {T} (A : SobolevTower T)
    q t :
    ordinaryTensorOperator q (A.realization q t)=(A.smoothField t).jetLp q := by
  simp only [← A.smoothField_realization q t]
  exact ordinaryTensorOperator_apply _ q

end EulerOrdinarySobolev
