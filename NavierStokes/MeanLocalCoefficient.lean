module

public import NavierStokes.WeightedClasses
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude

@[expose] public section

namespace NavierStokes.MeanLocalCoefficient

noncomputable section

open WeightedClasses
open scoped BigOperators ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- A smooth coefficient with unweighted derivative estimates only on the
specified band-dependent sets. Constants are uniform in band and point. -/
structure LocalCoefficientBounds (s : StripData D) (A : ℕ → Set D) (α : ℝ)
    (f : ℕ → D → ℝ) : Prop where
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) s.domain
  bounds : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ n x, x ∈ s.domain → x ∈ A n → ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ majorant s (fun _ _ => 1) α C p n x

namespace LocalCoefficientBounds

variable {s : StripData D} {A B : ℕ → Set D} {α β : ℝ}
  {f g : ℕ → D → ℝ}

end LocalCoefficientBounds

end

end NavierStokes.MeanLocalCoefficient
