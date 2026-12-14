module
public import Euler.TransversePacketCorrector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Euler.CylinderSlowCurlTime
import Euler.TransversePacketProvider
import Euler.TransversePacketTimeData
public import Euler.PacketCylinderField
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
