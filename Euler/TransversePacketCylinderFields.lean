module

public import Euler.PacketCylinderField
public import Euler.TransversePacketCorrectorSupport
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Actual cylinder-path witnesses for the constructed transverse solution and corrector. -/

noncomputable section

namespace EulerTransversePacketProvider.Forcing

open Set EulerSmoothLimit EulerPacketProfileRecursion EulerPacketCylinderField
  EulerCylinderSmoothOrbit EulerLpCylinderPaths

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw : VectorField} (G : Forcing P D raw) (I : InitialData P D)

def vectorField : Field P D.T (G.vector I) where
  path := G.fullVelocityPath I
  orbit := G.velocityPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullVelocityPath I) (G.velocityPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

def vectorDerivativeField : Field P D.T (G.vectorDerivative I) where
  path := G.fullDerivativePath I
  orbit := G.derivativePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.fullDerivativePath I) (G.derivativePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

theorem vectorField_time : TimeDerivative D.T_pos.le (G.vectorField I) (G.vectorDerivativeField I) :=
  G.fullVelocityPath_time I

def correctorField : Field P D.T (G.corrector I) where
  path := G.correctorPath I
  orbit := G.correctorPath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorPath I) (G.correctorPath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

def correctorDerivativeField : Field P D.T (G.correctorDerivative I) where
  path := G.correctorTimePath I
  orbit := G.correctorTimePath_orbit I
  raw_eq t x θ := by
    change pointField P (G.correctorTimePath I) (G.correctorTimePath_orbit I)
      (D.clamp t) (x,(θ : AddCircle P)) = _
    rw [Data.clamp_coe]

end EulerTransversePacketProvider.Forcing
