module

public import NavierStokes.ClosedIntervalJetAlgebra
public import NavierStokes.ReferenceUniformJets
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SizeOf

@[expose] public section

/-! # Reference history and stock bounds chosen before amplitude and width -/

noncomputable section

namespace NavierStokes.ReferenceUniformStocks

open Set Filter MeasureTheory ProfileHistories ReferencePath
open ReferenceUniformJets ClosedIntervalJetAlgebra
open scoped Topology ContDiff

namespace Uniform

variable {ι κ : Type*} {k : ℕ} {F G : ι → ℝ → ℝ}

end Uniform

section ActualReference

open NaturalProfile

variable {h j σ Λ : ℝ} {P0 : ℝ → ℝ}
    (d : NaturalAxisCoefficients.AnalyticInputs h j σ P0)

/-- All amplitudes and all admissible cutoff widths are quantified together. -/
structure Choice (Λ : ℝ) where
  C : ℝ
  C_ge_one : 1 ≤ C
  profile : NaturalEntrance.CoefficientProfile d Λ C
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt : 2*δ < rampLimit

namespace Choice

variable {d}

end Choice

variable (hΛ : 0 < Λ) (hP0 : ContDiff ℝ ∞ P0)

end ActualReference

end NavierStokes.ReferenceUniformStocks
