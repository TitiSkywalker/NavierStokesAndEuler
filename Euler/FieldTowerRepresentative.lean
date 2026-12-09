module

public import Euler.SobolevJointEvaluation
public import Euler.AllOrderCorrectionData
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Canonical smooth pointwise representatives of any genuine all-order
field tower. All spatial regularity follows from its actual Sobolev jets. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerCylinderSobolev EulerSpatialSobolevInverse EulerSobolevPointEvaluation
  EulerSobolevJointEvaluation EulerSmoothPressureRepresentative EulerMetricTransport
  EulerVolterraConvolution
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

def spatialJet (q : ℕ) (t : Icc (0 : ℝ) T) :
    SpatialJet P standardDirection q (A.field t) :=
  A.value_eq q t ▸ toJet P (A.realization q t)

def pointField (t : Icc (0 : ℝ) T) (x : LiftDomain P) : Vector3 :=
  pointEvaluation P x (A.realization 3 t)

theorem pointField_ae t :
    (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] A.pointField t := by
  have h := representative_ae P (A.realization 3 t)
  rw [A.value_eq] at h
  exact h

theorem pointField_joint_continuous : Continuous A.pointField.uncurry :=
  path_representative_joint_continuous P (A.realization 3)

theorem pointField_unique t g
    (hg : Continuous g)
    (ha : (A.field t : LiftDomain P → Vector3) =ᵐ[liftMeasure P] g) :
    A.pointField t = g :=
  Measure.eq_of_ae_eq ((A.pointField_ae t).symm.trans ha)
    (Continuous.uncurry_left t A.pointField_joint_continuous) hg

theorem pointField_smooth t x :
    ContDiff ℝ ∞ (localFieldLift P (A.pointField t) x) := by
  obtain ⟨g,hg,ha⟩ := exists_smooth_representative P (A.field t) (A.spatialJet · t)
  rw [A.pointField_unique t g (smoothField_continuous P g hg) ha]
  exact hg x

theorem restrict_realization {p q} h t :
    restrictOperator P h (A.realization p t) = A.realization q t := by
  apply value_injective P
  simp [value_restrictOperator,A.value_eq]

theorem pointField_eq_high q hq t
    x :
    A.pointField t x = pointEvaluation P x (restrictOperator P hq (A.realization q t)) :=
  congrArg (pointEvaluation P x) (A.restrict_realization hq t).symm

end EulerAllOrderCorrectionData.FieldTower
