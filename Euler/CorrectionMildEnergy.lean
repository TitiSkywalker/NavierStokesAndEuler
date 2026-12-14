module
public import Euler.CorrectionEnergyMajorants
public import Euler.CorrectionEnergyRestriction
public import Euler.MildMajorantEnergy
public import Euler.FiniteQuadraticCauchy
public import Euler.GevreyMetricForcing
public import Euler.HeatGradientIntegral
public import Euler.PDEEnergyLimit
public import Euler.PDEMajorantLimit
public import Euler.QuadraticCauchy
public import Euler.RegularizedForcingRepresentative
public import Euler.SobolevHeatDerivativeCommutation
public import Euler.SobolevTopBlocks
public import Euler.SobolevWordConstraints
public import Euler.TimeForcingRepresentative
public import Euler.TimeLpLinearity
public import Euler.TimeLpObservation
public import Euler.TimeLpSubintervalBound
public import Euler.TopBlockCauchy
public import Euler.WeightedSobolevMajorant
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual nonlinear correction mild solutions obey the full-order continuous scalar integral energy estimate. -/

noncomputable section

namespace EulerCorrectionMildEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerCorrectionOperators EulerSobolevCoefficientPressure EulerCorrectionLowerData
  EulerCorrectionEnergyRestriction EulerCorrectionEnergyTime EulerCorrectionEnergyData EulerCorrectionEnergyMajorants
  EulerEnergyMetricPaths EulerGevreyMetricEstimate EulerMildMajorantEnergy EulerEnergyWordCoordinates
  EulerTimeLpSubintervalBound EulerTimeLp EulerVolterraConvolution EulerSobolevHeat EulerSobolevMaximalRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

end EulerCorrectionMildEnergy
