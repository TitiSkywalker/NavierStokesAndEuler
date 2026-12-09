module

public import Euler.MeanPacketContract
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The actual localized mean initial condition vanishes when the source
boundary coefficient L is zero. -/

noncomputable section


namespace EulerMeanPacketProvider

open Set MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerMeanBoundary
  EulerPacketProfileRecursion

namespace Forcing

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

theorem vector_initial_zero (hL : D.L = 0) x θ :
    G.vector (0,(x,θ)) = 0 := by
  have h := G.initial_vector_ae θ
  rw [(show D.L • (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos))
      (G.solution.label 0 : L2) = 0 by
      exact (congrArg (fun c => c • (boundaryOperator (scaledCutoff D.ℓ D.ℓ_pos))
        (G.solution.label 0 : L2)) hL).trans (zero_smul ℝ _))] at h
  exact congrFun (Measure.eq_of_ae_eq (h.trans (Lp.coeFn_zero Space 2 volume) : (fun y => G.vector (0,(y,θ))) =ᵐ[volume] (fun _ => (0 : Space))) ((G.vector_spatial_smooth 0).continuous.comp (continuous_id.prodMk continuous_const) : Continuous (fun y => G.vector (0,(y,θ)))) continuous_const) x

end Forcing

theorem meanSolve_zero_initial D (hL : D.L = 0) raw
    (h : Nonempty (Forcing D raw)) x θ :
    (meanSolve D raw).1 (0,(x,θ)) = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).vector_initial_zero hL x θ

end EulerMeanPacketProvider
