module
public import NavierStokes.PositiveAxisExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Covering.Besicovitch
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.PositiveAxisDifferential

open Set Filter
open scoped Topology Interval
open VolterraAnalyticBounds NilpotentVolterra
open PositiveAxisExistence (matrixOperator matrixOperator_apply matrixOperator_toMatrix)

local instance : NormedAddCommGroup (Matrix (Fin 6) (Fin 6) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 6 → Fin 6 → ℂ))
local instance : NormedSpace ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
  inferInstanceAs (NormedSpace ℂ (Fin 6 → Fin 6 → ℂ))

section Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end Families

/-- Ordinary competitors are described by their values, holomorphic parameter
slices, zero axis data, and actual radial derivatives. No integral equation,
path-space holomorphy, or norm smallness is assumed. -/
structure IsDifferentialSolution (R : ℝ) (U : Set ℂ) (A₀ A₁ : Coeff) (f W : Field) : Prop where
  jointly_continuous : ContinuousOn (fun p : ℝ × ℂ => W p.1 p.2) (Icc (0 : ℝ) R ×ˢ U)
  parameter_holomorphic : ∀ r ∈ Icc (0 : ℝ) R, ∀ i,
    DifferentiableOn ℂ (fun z => W r z i) U
  axis_zero : ∀ z ∈ U, W 0 z = 0
  equation : ∀ r ∈ Ioo (0 : ℝ) R, ∀ z ∈ U, ∀ i,
    HasDerivAt (fun s => W s z i)
      (equationRHS A₀ A₁ f W r z i - ((exponent i : ℝ) / r) • W r z i) r

section Conversion

variable {R : ℝ} (hR : 0 ≤ R) {U : Set ℂ} (hU : IsOpen U)
  {A₀ A₁ : Coeff} {f W : Field}
  (hA₀ : ContinuousOn (fun p : ℝ × ℂ => A₀ p.1 p.2) (Icc (0 : ℝ) R ×ˢ U))
  (hA₁ : ContinuousOn (fun p : ℝ × ℂ => A₁ p.1 p.2) (Icc (0 : ℝ) R ×ˢ U))
  (hf : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc (0 : ℝ) R ×ˢ U))
  (hW : IsDifferentialSolution R U A₀ A₁ f W)

include hR hU hA₀ hA₁ hf hW

end Conversion

end NavierStokes.PositiveAxisDifferential
