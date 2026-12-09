module

public import Euler.ConstantCorrectionData
public import Euler.FieldTowerPhysicalContinuity
public import Euler.ExactLiftedGraphPressure
public import Euler.BoundedEvaluationDifferentiation
public import Euler.GraphDivergence
public import Euler.PacketCorrectionCoefficientParity
public import Euler.PacketInitializedCorrectionChoice
public import Euler.PacketInitializedCorrectionParity
public import Euler.PacketPrimarySourceParity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.LpSmoothField

@[expose] public section

/-! With spatial scale one and angular direction zero, the zero-angle
slice of the actual exact lifted solution solves ordinary three-dimensional
Euler. The scalar pressure is the canonical normalized graph potential. -/

noncomputable section

namespace EulerConstantEuler

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLiftedGradientSpace EulerAllOrderCorrectionData EulerAllOrderDriftCorrection
  EulerConstantCorrection EulerMetricTransport EulerGraphPressurePotential
  EulerVolterraConvolution EulerLagrangian EulerLpTranslation
open scoped ContDiff

local instance : NormedAddCommGroup Space := inferInstance
local instance : NormedSpace ℝ Space := inferInstance
local instance : NormedAddCommGroup LiftTangent := inferInstance
local instance : NormedSpace ℝ LiftTangent := inferInstance

def inclusion : (ℝ × Space) →L[ℝ] (ℝ × LiftTangent) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (inl ℝ Space ℝ)

@[simp] theorem inclusion_apply t x : inclusion (t,x)=(t,(x,0)) := rfl

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T} {F R : FieldTower P T}
  {B : Budget P hT (data P F R)} (S : ExactLiftedPacket P hT (data P F R) B)

def velocity (q : ℝ × Space) : Space := S.rawVelocity (q.1,(q.2,0))
def pressure (q : ℝ × Space) : ℝ := S.rawGraphPotential 1 q
def force (q : ℝ × Space) : Space := S.rawPressure (q.1,(q.2,0))

theorem velocity_hasFDerivAt t (ht : t ∈ Ioo 0 T) (x : Space) :
    HasFDerivAt (velocity S)
      ((fderiv ℝ S.rawVelocity (t,(x,0))).comp inclusion) (t,x) := ((S.rawVelocity_hasFDerivAt t ht (x,0)).differentiableAt.hasFDerivAt).comp (t,x) (inclusion.hasFDerivAt : HasFDerivAt (inclusion : ℝ × Space → ℝ × LiftTangent) inclusion (t,x))

theorem force_joint_continuous : Continuous (force S) := by
  change Continuous (fun q : ℝ × Space => S.pressure.pointField
    (projIcc 0 T hT.le q.1) (coveringMap P (q.2,0)))
  exact S.pressure.pointField_joint_continuous.comp
    (((continuous_projIcc : Continuous (projIcc 0 T hT.le)).comp continuous_fst).prodMk
      ((coveringMap_isOpenQuotient P).continuous.comp
        (continuous_snd.prodMk continuous_const)))

theorem pressure_smooth t : ContDiff ℝ ∞ (fun x => pressure S (t,x)) :=
  S.rawGraphPotential_smooth 1 (by norm_num [data]) t

theorem pressure_gradient t x :
    _root_.gradient (fun y => pressure S (t,y)) x=force S (t,x) := by
  simpa [data,pressure,force,one_smul,inner_zero_left,mul_zero] using (S.rawGraphPotential_gradient 1 (by norm_num [data]) t x)

theorem velocity_divergence t x :
    divergence (fun y => velocity S (t,y)) x=0 := by
  rw [divergence_eq_coordinate_sum]
  simpa [velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,
    cylinderGraph,coveringMap,data,inner_zero_left,mul_zero] using (S.graphVelocity_divergence 1 (by norm_num [data]) (projIcc 0 T hT.le t) x)

theorem momentum t (ht : t ∈ Ioo 0 T) x :
    momentumResidual (velocity S) (pressure S) (t,x)=0 := by
  unfold momentumResidual
  rw [(velocity_hasFDerivAt S t ht x).fderiv,comp_apply,inclusion_apply,pressure_gradient]
  have h := S.raw_normalized_equation t ht (x,0)
  simp [data,tower,coefficient,zero_apply,smul_zero,Finset.sum_const_zero,
    add_zero,transportDirection,one_smul,inner_zero_left,id_apply] at h
  rw [(show (1,(velocity S (t,x),0)) =
      ((1,0) : ℝ × LiftTangent)+(0,(velocity S (t,x),0)) by simp),map_add]
  exact h

def field (t : Icc (0 : ℝ) T) : SmoothL2Field Space where
  field := S.velocity.physicalPointField 1 0 t
  smooth := S.velocity.physicalPointField_smooth 1 0 t
  integrable n := S.velocity.physicalTensor_memLp 1 0 n t

theorem field_apply t x :
    (field S t).field x=velocity S (t,x) := by
  simp [field,FieldTower.physicalPointField,EulerCylinderPhysicalTensor.physicalField,
    velocity,ExactLiftedPacket.rawVelocity,FieldTower.rawField,cylinderGraph,
    coveringMap,projIcc_of_mem hT.le t.property,inner_zero_left,mul_zero]

theorem field_jetLp n t :
    (field S t).jetLp n=S.velocity.physicalTensorPath 1 0 n t := by aesop

theorem field_jetLp_continuous n : Continuous (fun t => (field S t).jetLp n) := by
  simp [field_jetLp]
  apply (S.velocity.physicalTensorPath 1 0 n).continuous

theorem velocity_smooth t : ContDiff ℝ ∞ (fun x => velocity S (t,x)) := by
  have h := S.velocity.physicalPointField_smooth 1 0 (projIcc 0 T hT.le t)
  change ContDiff ℝ ∞ (fun x => S.velocity.pointField (projIcc 0 T hT.le t) (cylinderGraph P 1 0 x)) at h
  simpa [cylinderGraph,inner_zero_left,mul_zero,velocity,ExactLiftedPacket.rawVelocity,
    FieldTower.rawField,coveringMap] using h

end EulerConstantEuler
