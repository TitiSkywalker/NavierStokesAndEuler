module

public import Euler.MeanPacketJets
public import Euler.MeanPacketParity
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

/-! The proved raw-field contract of the concrete admissible mean solver. -/

noncomputable section

namespace EulerMeanPacketProvider

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion

variable (D : Data) (raw : VectorField) (h : Nonempty (Forcing D raw))

include h

theorem meanSolve_angle_independent (t : ℝ) (x : Space) (θ η : ℝ) :
    (meanSolve D raw).1 (t,(x,θ)) = (meanSolve D raw).1 (t,(x,η)) ∧
      (meanSolve D raw).2 (t,(x,θ)) = (meanSolve D raw).2 (t,(x,η)) := by
  rw [meanSolve_of_admissible D raw h]
  exact ⟨(Classical.choice h).vector_angle_independent t x θ η,
    (Classical.choice h).scalar_angle_independent t x θ η⟩

theorem meanSolve_divergence (t : Icc (0 : ℝ) D.T) (x : Space) (θ : ℝ) :
    divergence (fun y => D.inverseFrame (t,(y,θ)) ((meanSolve D raw).1 (t,(y,θ)))) x = 0 := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).inverse_vector_divergence t x θ

theorem meanSolve_initial_support (θ : ℝ) :
    tsupport (fun x => (meanSolve D raw).1 (0,(x,θ))) ⊆ {x : Space | ‖D.ℓ • x‖ ≤ 2} := by
  rw [meanSolve_of_admissible D raw h]
  exact (Classical.choice h).initial_vector_support θ

end EulerMeanPacketProvider
