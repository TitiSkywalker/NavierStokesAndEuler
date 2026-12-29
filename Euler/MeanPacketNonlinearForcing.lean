module
public import Euler.MeanPacketForcingProduct
public import Euler.SmoothL2CoefficientPath
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Nonlinear closure of actual admissible mean forcing

Sobolev evaluation supplies bounded coefficients from one actual smooth L²
factor. Consequently finite-dimensional bilinear products preserve the
literal spatial L² jets and their time continuity without an extra product
regularity assumption.
-/

noncomputable section

namespace EulerMeanPacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients
  EulerMeanSobolevBoundedField EulerPacketPointJets EulerPacketProfileRecursion

namespace Forcing

variable {D : Data} {raw raw' : VectorField}

/-- Admissibility depends only on the raw field on the actual time interval. -/
def congr (G : Forcing D raw)
    (heq : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw' (t,(x,θ)) = raw (t,(x,θ))) : Forcing D raw' where
  slices := G.slices
  jets_continuous := G.jets_continuous
  path := G.path
  path_eq := G.path_eq
  raw_eq t x θ := (heq t x θ).trans (G.raw_eq t x θ)

end Forcing

end EulerMeanPacketProvider
