module

public import Euler.SmoothL2CoefficientPath
public import Euler.MeanPacketForcingProduct
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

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
