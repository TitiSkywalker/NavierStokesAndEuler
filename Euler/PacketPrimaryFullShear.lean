module

public import Euler.PacketPrimaryFactorization
public import Euler.CylinderScalarParity
public import Euler.PacketCylinderPressureLocality
public import Euler.TransversePacketJets
public import Euler.TransversePacketPrimaryPressure
public import Euler.PacketPrimaryShearIdentity

@[expose] public section

/-! Exact rank-one primary shear throughout the joined history and forward
interval, obtained from the proved factorization of the actual primary. -/

noncomputable section

namespace EulerPacketPrimaryShear

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLiftedGradientSpace EulerGraphPullback EulerPacketNormalizedPrimary
  EulerTransversePacketProvider EulerPacketTerminalDatum EulerTransversePacketPrimary
  EulerSpatialCutoffs EulerPeriodicProfile EulerPacketPrimaryFactorization
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)

end EulerPacketPrimaryShear
