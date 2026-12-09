module

public import Euler.SobolevWordBlocks
public import Euler.DivergenceFreeHeat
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

/-! The actual lifted gradient and divergence constraints persist under every available strong derivative word. -/

noncomputable section

namespace EulerSobolevWordConstraints

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks EulerDivergenceFreeHeat

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine orthogonal lifted gradient projection acting on the complete Sobolev scale. -/
def sobolevGradientProjection (q : ℕ) (κ : ℝ) (m : Vector3) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (gradientProjection period κ m)
    (fun a f => (gradientProjection_translation period κ m a f).symm)

/-- Its zeroth coordinate is exactly the original L² orthogonal projection. -/
theorem sobolevGradientProjection_value {q} κ m u :
    value period (sobolevGradientProjection period q κ m u) = gradientProjection period κ m (value period u) := rfl

/-- The actual Sobolev gradient projection acts on each genuine derivative coordinate. -/
theorem sobolevGradientProjection_word {q n} hn κ m
    u (w : Fin n → Fin 4) :
    word period (sobolevGradientProjection period q κ m u) hn w =
      gradientProjection period κ m (word period u hn w) := rfl

/-- Every actual derivative word of a divergence-free field remains divergence-free. -/
theorem word_divergenceFree {q n} hn κ m
    (u : SobolevSpace period q) (hu : value period u ∈ divergenceFreeSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ divergenceFreeSpace period κ m := by
  apply (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.1
  apply Subtype.ext
  change gradientProjection period κ m (word period u hn w) = 0
  rw [← sobolevGradientProjection_word period hn κ m u w,
    (fun {q : ℕ} κ m u
      (hu : value period u ∈ divergenceFreeSpace period κ m) ↦ show sobolevGradientProjection period q κ m u = 0 by
        apply value_injective period
        simp only [sobolevGradientProjection_value]
        exact (gradientEvaluation_zero_iff period κ m u).2 hu) κ m u hu]
  rfl

/-- Every actual derivative word of a lifted pressure gradient remains in the lifted gradient space. -/
theorem word_gradient {q n} hn κ m
    (u : SobolevSpace period q) (hu : value period u ∈ gradientSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ gradientSpace period κ m := by
  apply (gradientSpace period κ m).starProjection_eq_self_iff.1
  change gradientProjection period κ m (word period u hn w) = word period u hn w
  rw [← sobolevGradientProjection_word period hn κ m u w,
    (fun {q : ℕ} κ m u
      (hu : value period u ∈ gradientSpace period κ m) ↦ show sobolevGradientProjection period q κ m u = u by
        apply value_injective period
        rw [sobolevGradientProjection_value]
        exact (gradientSpace period κ m).starProjection_eq_self_iff.2 hu) κ m u hu]

end EulerSobolevWordConstraints
