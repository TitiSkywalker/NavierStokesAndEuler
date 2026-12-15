module
public import Euler.CylinderEndpointUnitBounds
public import Euler.BoundedCoefficientJets
public import Euler.BoundedFieldTimeDerivative
public import Euler.CoerciveEndpointBounds
public import Euler.CylinderActionWords
public import Euler.CylinderDirichletPhysicalBounds
public import Euler.CylinderDirichletRegularity
public import Euler.CylinderTerminalAmplitude
public import Euler.FixedEvolutionNaturality
public import Euler.GramNaturality
public import Euler.H6Pressure
public import Euler.IsometricActionCalculus
public import Euler.LinearDuhamelOperator
public import Euler.LinearFundamentalExistence
public import Euler.LpCylinderCoefficientTime
public import Euler.LpCylinderPathBounds
public import Euler.LpCylinderRectangularRegularity
public import Euler.LpDerivativeMap
public import Euler.LpOperatorFieldAlgebra
public import Euler.MeanBoundaryTranslation
public import Euler.MeanCoefficientPathJets
public import Euler.MeanCutoffTaylor
public import Euler.MeanPathLpBlocks
public import Euler.PacketMajorantShift
public import Euler.ParameterSobolevLocal
public import Euler.ParameterSobolevProductAt
public import Euler.ParameterSobolevProductGevrey
public import Euler.ParameterSobolevScaling
public import Euler.ParameterWordInverse
public import Euler.ParameterWordLocal
public import Euler.TimeH1ContinuousDerivative
public import Euler.TimeH1SobolevReconstruction
public import Euler.TimeH1WeakPairing
public import Euler.TimeLpAccelerationSobolev
public import Euler.TimeLpStrongContinuity
public import Euler.TransverseEndpointDifference
public import Euler.TransverseEndpointUniqueness
public import Euler.TransverseFrameCoordinates
public import Euler.TransverseNormalResidual
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
The actual primary endpoint map at arbitrary terminal amplitude. These
fixed-Hq external-word estimates retain the same radius for every amplitude
and shift. The radius guards depend only on the coefficient budget.
-/

noncomputable section

namespace EulerCylinderDirichlet.Coefficients.EndpointBudget

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : Coefficients T U E} {ι : Type*} [Fintype ι] {q : ℕ}
  (L : EndpointBudget D ι q) (directions : ι → LiftTangent)
  (hdir : ∀ i, ‖directions i‖ ≤ 1)
  (Y : CylinderL2 P U) (hY : ContDiff ℝ ∞ (fun a : LiftTangent => translate P a Y))
  (A : ℝ) (hA : 0 ≤ A) (d : ℕ)
  (hYb : ∀ n, block directions q (fun a : LiftTangent => translate P a Y) n 0 ≤ A*majorant L.R d n)

include hdir hY hA hYb

end EulerCylinderDirichlet.Coefficients.EndpointBudget
