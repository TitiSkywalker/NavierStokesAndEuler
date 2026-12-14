module
public import NavierStokes.GenericDiagonalSchedule
public import NavierStokes.GenericSupportedPolynomial
public import NavierStokes.GenericJetRateAlgebra
public import NavierStokes.GenericRealizationBounds
public import NavierStokes.MixedFiniteBackground
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# A single smooth diagonal realization with finite differential-polynomial tests

All estimates are on the actual cutoff series. The same schedule supplies every
jet order and an arbitrary finite set of extra tests at each stage. Residual
transfer permits independently varying residual gains and coefficient growth
only on the common support of each nonconstant monomial.
-/

noncomputable section

namespace NavierStokes.GenericRealization

open Set Filter DiagonalResidual GenericRealizationBounds GenericDifferentialPolynomial
open scoped Topology ContDiff BigOperators

variable {D : Type*}

/-- Approach the singular scale uniformly over the full prescribed domain. -/
def scaleApproach (U : Set D) (q : D → ℝ) : Filter D :=
  comap q (𝓝[>] (0 : ℝ)) ⊓ 𝓟 U

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

variable {ι : Type*}

/-- Properties derived for one selected schedule, rather than new schedules
chosen after the derivative order or the polynomial has been supplied. -/
structure Properties (U : Set D) (q : D → ℝ) (base : ι → D → ℝ)
    (A : ι → ℕ → D → ℝ) (g L : ℕ → ℝ) (a : ℕ → ℕ) : Prop where
  positive : ∀ j, 0 < a j
  doubling : ∀ j, 2 * a j ≤ a (j + 1)
  strictMono : StrictMono a
  tends : Tendsto (fun j => (a j : ℝ)) atTop atTop
  locallyFinite : ∀ i, LocallyFinite (fun j =>
    Function.support (fun x : U => SolenoidalDiagonal.cutStage (fun j => (a j : ℝ)) q
      (CutStageEstimates.positiveStages (A i)) j x))
  smooth : ∀ i, ContDiffOn ℝ ∞ (realized (fun j => (a j : ℝ)) q (base i) (A i)) U
  approximation : ∀ i, Nonempty (ApproximationRates (scaleApproach U q) q (fun J => g (J + 1) / 2)
    (realized (fun j => (a j : ℝ)) q (base i) (A i)) (stage (base i) (A i)))
  exact_tail : ∀ i x, x ∈ U → ∀ J m, m ≤ J + 3 → q x < 1 / (2 * (a J : ℝ)) →
    ‖iteratedFDeriv ℝ m (fun y => realized (fun j => (a j : ℝ)) q (base i) (A i) y -
      stage (base i) (A i) J y) x‖ ≤
      (1 / 2 : ℝ) ^ J * q x ^ (g (J + 1) / 2 - CutStageEstimates.cutLoss L m)
  outer_zero : ∀ i x, ContinuousAt q x → 1 / (a 0 : ℝ) < q x →
    SolenoidalDiagonal.potentialSum (fun j => (a j : ℝ)) q
      (CutStageEstimates.positiveStages (A i)) =ᶠ[𝓝 x] (fun _ => 0)

end NavierStokes.GenericRealization
