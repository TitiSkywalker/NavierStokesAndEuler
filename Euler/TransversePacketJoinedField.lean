module
public import Euler.TransversePacketJoinedPaths
public import Euler.ContinuousAccelerationGevrey
public import Euler.CylinderDirichletEquation
public import Euler.CylinderDirichletParity
public import Euler.CylinderDirichletRegularity
public import Euler.CylinderDirichletSupport
public import Euler.CylinderLocalSupport
public import Euler.DeformationTimeInverse
public import Euler.FixedEvolutionNaturality
public import Euler.FixedEvolutionRegularity
public import Euler.GramNaturality
public import Euler.PacketCurlTime
public import Euler.PacketNormalTimeMap
public import Euler.PacketPeriodicPotential
public import Euler.SourcePotentialTime
public import Euler.TimeH1ReconstructionNaturality
public import Euler.TimeLpAccelerationForcing
public import Euler.TransversePacketCorrectorSupport
public import Euler.TransversePacketCylinderFields
public import Euler.TransversePacketHistoryPressure
public import Euler.TransverseParameterRegularity
public import Euler.CylinderSliceRepresentatives
public import Euler.TransversePacketPressureGradient
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The complete transverse history/forward field as a genuine cylinder path

All raw fields are canonical continuous representatives of the constructed
L² paths. Restriction recovers the actual history and forward solutions.
-/

noncomputable section

namespace EulerTransversePacketJoin

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderSmoothOrbit EulerCylinderScalarPrimitive EulerPacketProfileRecursion
  EulerTransversePacketProvider EulerPacketCylinderField EulerLpCylinderPaths
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw : VectorField} (G : Forcing P D raw)

def vector : VectorField := fun z =>
  pointField P (velocityPath τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorDerivative : VectorField := fun z =>
  pointField P (derivativePath τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def scalar : ScalarField := fun z =>
  scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (D.clamp z.1) (z.2.1,(z.2.2 : AddCircle P))

def vectorField : Field P D.T (vector τ hτ hτT B G) where
  path := velocityPath τ hτ hτT B G
  orbit := velocityPath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vector,Data.clamp_coe]

def vectorDerivativeField : Field P D.T (vectorDerivative τ hτ hτT B G) where
  path := derivativePath τ hτ hτT B G
  orbit := derivativePath_orbit τ hτ hτT B G
  raw_eq t x θ := by simp only [vectorDerivative,Data.clamp_coe]

theorem vectorField_time : TimeDerivative D.T_pos.le (vectorField τ hτ hτT B G)
    (vectorDerivativeField τ hτ hτT B G) := velocityPath_time τ hτ hτT B G

theorem scalar_eq_pointField (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      scalarPointField P (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
        t (x,(θ : AddCircle P)) := by simp only [scalar,Data.clamp_coe]

def scalarGradientField : Field P D.T (pressureGradient (scalar τ hτ hτT B G)) :=
  EulerPacketCylinderField.scalarGradientField (scalar τ hτ hτT B G)
    (pressurePath τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (scalar_eq_pointField τ hτ hτT B G)

theorem vector_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      B.field (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (pastVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (pastVelocity_orbit τ hτ hτT B G) tg t (velocityPath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

theorem vectorDerivative_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      B.derivativeField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (pastDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (pastDerivative_orbit τ hτ hτT B G) tg t (derivativePath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he

theorem scalar_left (t : Icc (0 : ℝ) τ) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      B.pressureField (G.initial τ hτ hτT.le) t (x,(θ : AddCircle P)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,t.property.1,t.property.2.trans hτT.le⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (pastPressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (pastPressure_orbit τ hτ hτT B G) tg t (pressurePath_left τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (congrFun (B.pressureField_eq_scalarPointField
    (G.initial τ hτ hτT.le) t) (x,(θ : AddCircle P))).symm

theorem vector_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    vector τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vector (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (velocityPath τ hτ hτT B G)
    (futureVelocity τ hτ hτT B G) (velocityPath_orbit τ hτ hτT B G)
    (futureVelocity_orbit τ hτ hτT B G) tg tf (velocityPath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (velocityPath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (((G.tail τ hτ.le hτT).vectorField (forwardInitial τ hτ hτT B G)).raw_eq tf x θ).symm

theorem vectorDerivative_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    vectorDerivative τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).vectorDerivative (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (pointField_eq_of_slice_eq P (derivativePath τ hτ hτT B G)
    (futureDerivative τ hτ hτT B G) (derivativePath_orbit τ hτ hτT B G)
    (futureDerivative_orbit τ hτ hτT B G) tg tf (derivativePath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change pointField P (derivativePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans (((G.tail τ hτ.le hτT).vectorDerivativeField (forwardInitial τ hτ hτT B G)).raw_eq tf x θ).symm

theorem scalar_right (t : Icc τ D.T) (x : Space) (θ : ℝ) :
    scalar τ hτ hτT B G (t,(x,θ)) =
      (G.tail τ hτ.le hτT).scalar (forwardInitial τ hτ hτT B G) ((t : ℝ)-τ,(x,θ)) := by
  let tg : Icc (0 : ℝ) D.T := ⟨t,hτ.le.trans t.property.1,t.property.2⟩
  let tf : Icc (0 : ℝ) (D.T-τ) := ⟨(t : ℝ)-τ,sub_nonneg.mpr t.property.1,sub_le_sub_right t.property.2 τ⟩
  have he := congrFun (scalarPointField_eq_of_slice_eq P (pressurePath τ hτ hτT B G)
    (futurePressure τ hτ hτT B G) (pressurePath_orbit τ hτ hτT B G)
    (futurePressure_orbit τ hτ hτT B G) tg tf (pressurePath_right τ hτ hτT B G t)) (x,(θ : AddCircle P))
  change scalarPointField P (pressurePath τ hτ hτT B G) _ (D.clamp tg) _ = _
  rw [Data.clamp_coe]
  exact he.trans ((G.tail τ hτ.le hτT).scalar_eq_pointField (forwardInitial τ hτ hτT B G) tf x θ).symm

end EulerTransversePacketJoin
