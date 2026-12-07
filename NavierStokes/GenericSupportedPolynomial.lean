module

public import NavierStokes.GenericDifferentialPolynomial
public import NavierStokes.GenericRealizationBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SizeOf

@[expose] public section

noncomputable section

namespace NavierStokes.GenericDifferentialPolynomial

open Set Filter DiagonalResidual
open scoped Topology ContDiff BigOperators

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {l : Filter D} {q : D → ℝ} {U S : Set D}

/-- Tail data suffice for residual transfer; a coefficient independent of the
fields cancels exactly and therefore needs no growth bound in this step. -/
structure TailRates (l : Filter D) (q : D → ℝ) (gain : ℕ → ℝ)
    (f : D → ℝ) (stage : ℕ → D → ℝ) where
  loss : ℕ → ℝ
  threshold : ℕ → ℕ
  rate : ∀ m J, threshold m ≤ J →
    JetRate l q (fun x => f x - stage J x) m (gain J - loss m)

/-- A finite differential polynomial in normal form, allowing coefficients
whose growth bounds are local to a different common support for every term. -/
structure SupportedPolynomial (D ι : Type*) where
  constant : D → ℝ
  terms : List ((D → ℝ) × Expression D ι Empty)

namespace SupportedPolynomial

variable {ι : Type*}

end SupportedPolynomial

end NavierStokes.GenericDifferentialPolynomial
