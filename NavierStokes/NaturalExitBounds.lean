module
import Mathlib.Data.Nat.Choose.Multinomial
public import NavierStokes.NaturalEntrance
import NavierStokes.NaturalProfile
import NavierStokes.ProfileHistories
import Aesop.Tree.Data
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section

namespace NavierStokes.NaturalExitBounds

open Set NaturalProfile NaturalAxisCoefficients NaturalAxisBridge NaturalEntrance
open scoped ContDiff Topology

variable {h j σ : ℝ} {P0 : ℝ → ℝ} (d : AnalyticInputs h j σ P0)

def lowerConstant : ℝ := 5 / (32 * profileBound d.coefficients)

/-- The complete quantitative natural-exit conclusions, with the parameter
jet constants kept outside the choices of scale and normalization. -/
structure Estimates {Λ C : ℝ} (E : EntranceProfile d Λ C) (B : ℕ → ℝ) : Prop where
  phi_lower : ∀ Y ∈ Icc (0 : ℝ) (41 / 10), ∀ η ∈ Icc (-1 : ℝ) 1,
    1 / 8 < E.profile.family.phi (Y, η)
  source_lower : ∀ p, rescalePoint Λ p ∈ entranceSet →
    (19 / 20 : ℝ) * NaturalAxisData.L h p.2 * Λ * NaturalAxisData.chi h j σ p.2 + 5 / 2 <
      Sq h E.profile.family.f E.profile.family.U E.profile.family.Ubar p
  p1_lower : ∀ X η, 0 < X → Λ * X ≤ 41 / 10 → η ∈ Icc (-1 : ℝ) 1 →
    lowerConstant d ≤ p1 E.profile.family.f (X, η) / X
  p1_positive_upper : ∀ X η, 0 < X → Λ * X ≤ 41 / 10 → η ∈ Icc (-1 : ℝ) 1 →
    0 < p1 E.profile.family.f (X, η) ∧ p1 E.profile.family.f (X, η) ≤ B 0
  ns_error : ∀ p, rescalePoint Λ p ∈ entranceSet →
    |ns E.profile.family.U p - NaturalAxisData.Z h j P0 p.2 / NaturalAxisData.L h p.2| ≤
      AxisEvaluation.jetBound d.coefficients.epsilon 5 1 0 * profileErrorConstant d / Λ
  cone_margin : ∀ η ∈ Icc (-1 : ℝ) 1,
    2 + 1 / 4 < coneSize E.profile.family.f E.profile.family.U (4 / Λ, η)
  parameter_jets : ∀ m X, Λ * X ∈ Icc (0 : ℝ) (41 / 10) → ∀ η ∈ Icc (-1 : ℝ) 1,
    |iteratedDeriv m (fun ξ => E.profile.family.phi (Λ * X, ξ)) η| ≤ B m ∧
    |iteratedDeriv m (fun ξ => Real.log (E.profile.family.phi (Λ * X, ξ))) η| ≤ B m ∧
    |iteratedDeriv m (fun ξ => E.profile.family.u (Λ * X, ξ)) η| ≤ B m ∧
    |iteratedDeriv m (fun ξ => p1 E.profile.family.f (X, ξ)) η| ≤ B m ∧
    |iteratedDeriv m (fun ξ => ns E.profile.family.U (X, ξ)) η| ≤ B m

end NavierStokes.NaturalExitBounds
