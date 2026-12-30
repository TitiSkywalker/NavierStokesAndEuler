module
public import NavierStokes.ReferenceUniformJets
import NavierStokes.ClosedIntervalJetAlgebra
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
