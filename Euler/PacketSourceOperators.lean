module
public import Euler.PacketCylinderCoefficientData
public import Euler.MeanPacketProvider
public import Euler.ContinuousForcingTimeLp
public import Euler.GraphPressurePotential
public import Euler.LpDominatedConvergence
public import Euler.MeanBoundaryDerivative
public import Euler.MeanBoundaryPhysicalSupport
public import Euler.MeanClassicalConstraints
public import Euler.MeanClassicalSpatialTime
public import Euler.MeanClassicalWordBounds
public import Euler.MeanContinuousSobolev
public import Euler.MeanFixedCoefficientGevrey
public import Euler.MeanHarmonicComponents
public import Euler.MeanHarmonicCutoffEnergy
public import Euler.MeanHarmonicDerivatives
public import Euler.MeanHarmonicSmallBall
public import Euler.MeanL2Scaling
public import Euler.MeanLocalizedQuadraticBound
public import Euler.MeanPathTimeDerivative
public import Euler.MeanPhysicalTranslation
public import Euler.MeanPointwiseGramTranslation
public import Euler.MeanScalarProductDerivatives
public import Euler.MeanScaledBoundaryGevrey
public import Euler.MeanSourceSpatialRegularity
public import Euler.MeanSpatialTimeDerivative
public import Euler.MeanStrongCoordinates
public import Euler.MeanStrongGevrey
public import Euler.MeanTranslatedGevrey
public import Euler.MeanVelocityOperator
public import Euler.MeanWeakCurl
public import Euler.TimeH1ContinuousDerivative
public import Euler.TimeH1SobolevReconstruction
public import Euler.TimeLpStrongContinuity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Euler.TransversePacketCorrectorOperator
public import Euler.CylinderLocalSupport
public import Euler.TransversePacketCorrectorMean
public import Euler.TransversePacketCorrectorSupport
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Literal packet operators and coefficient witnesses from the given analytic source data. -/

noncomputable section

namespace EulerPacketCylinderField

open Set EulerSmoothLimit EulerMeanCoefficients EulerPacketPointJets EulerPacketProfileRecursion

def MatrixCoefficient.changeTime {T T' : ℝ} {raw : Domain → Space →L[ℝ] Space}
    (G : MatrixCoefficient T raw) (h : T = T') : MatrixCoefficient T' raw := h ▸ G

def VectorCoefficient.changeTime {T T' : ℝ} {raw : VectorField}
    (G : VectorCoefficient T raw) (h : T = T') : VectorCoefficient T' raw := h ▸ G

variable (P : ℝ) [Fact (0 < P)] (M : EulerMeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : EulerTransversePacketProvider.Data U) (I : EulerTransversePacketProvider.InitialData P D)

/-- Every linear solve and the curl corrector is the concrete source construction. -/
def sourceOperators : Operators where
  interval := Icc (0 : ℝ) M.T
  period := P
  inverseFrame z := D.FInv.field (D.clamp z.1) z.2.1
  strain := D.strain
  normal := D.normalField
  meanSolve := EulerMeanPacketProvider.meanSolve M
  highSolve := EulerTransversePacketProvider.highSolve P D I
  curlCorrector := D.curlCorrector P

/-- No regularity of a solved field or abstract operator family is an input here. -/
def sourceCoefficientData (hT : M.T = D.T) : CoefficientData P M.T (sourceOperators P M D I) where
  period_eq := rfl
  interval_eq := rfl
  inverse := (show MatrixCoefficient D.T (fun z => D.FInv.field (D.clamp z.1) z.2.1) from {
    path := D.FInv.field
    orbit := D.FInv.translation_contDiff
    raw_eq := fun t _ _ => by rw [EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  strain := (show MatrixCoefficient D.T D.strain from {
    path := D.M.field
    orbit := D.M.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.strain,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm
  normal := (show VectorCoefficient D.T D.normalField from {
    path := D.normal.field
    orbit := D.normal.translation_contDiff
    raw_eq := fun t _ _ => by
      simp only [EulerTransversePacketProvider.Data.normalField,EulerTransversePacketProvider.Data.clamp_coe]
  }).changeTime hT.symm

end EulerPacketCylinderField
