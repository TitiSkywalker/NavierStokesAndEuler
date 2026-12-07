module

public import NavierStokes.ModulatedCone
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf

@[expose] public section

noncomputable section

namespace NavierStokes.ModulatedProfileJetRates

open Set Filter Function ModulatedHistories
open scoped Topology ContDiff BigOperators

/-- One coefficient family and one local inverse branch serve all derivative
orders. Only the asymptotic threshold and constant may depend on the order. -/
structure SmoothRepairFamily (P : FiveProfileMoments.Patch) (b : ℝ)
    (A G : ℝ → ℝ) (d : ℝ → ℝ → Debt) (S : Set ℝ) where
  coefficients : ℝ → ℝ → Coeff
  smooth : ∀ N, ContDiff ℝ ∞ (coefficients N)
  region : ℝ → Set ℝ
  region_open : ∀ N, IsOpen (region N)
  threshold : ℝ
  threshold_ge_one : 1 ≤ threshold
  contains : ∀ N, threshold ≤ N → S ⊆ region N
  solves : ∀ N eta, eta ∈ region N →
    FiveProfileMoments.physicalMoments P b (A eta) (G eta) (coefficients N eta) = d N eta
  positive : ∀ N eta, eta ∈ region N → ∀ X, 0 < X →
    0 < FiveProfileMoments.physicalE P b (A eta) (coefficients N eta) X
  rates : ∀ q : ℕ, ∃ Nq C : ℝ, 1 ≤ Nq ∧ 0 < C ∧ ∀ N : ℝ, Nq ≤ N →
    JetBounds.FiniteJetBound q (coefficients N) S (C / N)

variable {a m p₁ p₂ : Point → ℝ} {K B : Set Point}

open ProfileHistories (RadialDomain Profiles)
open ParametricModulation ModulatedCone ModulatedCone.Repaired

end NavierStokes.ModulatedProfileJetRates
