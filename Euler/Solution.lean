module

public import Euler.ComparatorIdentification
public import Euler.ComparatorLocalEvolution
public import Euler.CompactVorticityContradiction
public import Euler.CanonicalVorticityConfinement
public import Euler.ComparatorMaximalSolution
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.String.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Euler.EulerFiniteLifespan
public import Euler.InitialDataBridge
public meta import Euler.ComparatorIdentification
public meta import Euler.ComparatorLocalEvolution
public meta import Euler.CompactVorticityContradiction
public meta import Euler.CanonicalVorticityConfinement
public meta import Euler.ComparatorMaximalSolution
public meta import Aesop.BuiltinRules
public meta import Init.BinderPredicates
public meta import Init.Core
public meta import Init.Data.String.Basic
public meta import Init.Data.Zero
public meta import Init.Grind.Cases
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.NotationExtra
public meta import Init.Prelude
public meta import Euler.EulerFiniteLifespan
public meta import Euler.InitialDataBridge

@[expose] public section

/-!
The independent solution to the unforced Euler Comparator challenge.
Its definitions come from `SolutionDefinitions`, never from the reference
module or its placeholder theorem.
-/

noncomputable section

namespace Euler

open ComparatorBridge EulerPacketInduction Set MeasureTheory
open scoped ENNReal Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem initialDatum_no_global_solution :
    ¬ (∃ v p, EulerExistenceAndSmoothnessR3 initialDatum.field v p) := by
  rintro ⟨v, p, h⟩
  exact finiteLifespan_contradiction_of_compact_vorticity lifespan h
    canonicalVorticityBall canonicalVorticityBall_compact
    (maximalVelocity_eq_of_compactCurlLocalUpgrade lifespan h
      canonical_vorticity_hasCompactSupport compactCurlLocalUpgrade)
    canonical_vorticity_eq_zero_outside

theorem euler_breakdown_R3 :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧
      ¬ (∃ v p, EulerExistenceAndSmoothnessR3 u₀ v p) := by
  exact ⟨initialDatum.field,
    initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
      initialDatum_compact initialDatum_divergence, initialDatum_no_global_solution⟩

-- Match the reference's elaboration of ENNReal suprema independently of import order.
attribute [local instance] CompletePartialOrder.toSupSet

theorem exists_compact_smooth_euler_singularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E) ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, velocityC1Norm (v · t)) < ⊤ ∧
        (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) < ⊤) ∧
      Filter.limsup (fun t : ℝ => velocityC1Norm (v · t)) (𝓝[<] Tstar) = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) Tstar, vorticityNorm (v · t)) = ⊤ ∧
      ¬ (∃ w q, EulerExistenceAndSmoothnessR3 u₀ w q) := by
  refine ⟨initialDatum.field, lifespan.duration, maximalVelocityExtension lifespan,
    maximalPressureExtension lifespan, ?_, initialDatum_compact, initialDatum_nonzero,
    lifespan.duration_pos, lifespan_le_one, maximal_sobolevSolution lifespan,
    maximalVelocityExtension_bounded_energy lifespan, ?_, ?_,
    maximalVelocityExtension_c1_limsup lifespan,
    maximalVelocityExtension_vorticity_integral lifespan, initialDatum_no_global_solution⟩
  · exact initialVelocityConditionDecay_of_compact initialDatum.field initialDatum.smooth
      initialDatum_compact initialDatum_divergence
  · intro T hT
    exact maximal_sobolev_existence_iff lifespan T hT
  · intro T hT
    exact ⟨maximalVelocityExtension_c1_locally_bounded lifespan T hT.1 hT.2,
      maximalVelocityExtension_vorticity_locally_integrable lifespan T hT.1 hT.2⟩

end Euler

#print axioms Euler.euler_breakdown_R3

#print axioms Euler.exists_compact_smooth_euler_singularity
