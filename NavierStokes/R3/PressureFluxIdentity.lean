module

public import NavierStokes.R3.LocalizedTransport
public import NavierStokes.R3.PressureRecoveryHelpers
public import NavierStokes.R3.PressureFunctionals
public import Init.Coe
public import Init.Core
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.R3.RieszLinearityDecay
open Complex

@[expose] public section

/-!
# From scalar pressure-gradient identification to the cutoff pressure flux

This module is an integration-by-parts bridge. Its input is an explicit
identification of every compact scalar pressure-gradient pairing. It does not
assume a pressure-flux formula or any bound on the pressure at infinity.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BigOperators

namespace NavierStokesR3.PressureFluxIdentity
open scoped ContDiff BigOperators

open ProblemStatement Comparison PressureRecovery HarmonicTestFunctionals
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness

theorem fluxFunction_smooth {χ : Space → ℝ} {w}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ χ x (w x)) :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_apply hw

theorem fluxFunction_hasCompactSupport {χ : Space → ℝ}
    (hcχ : HasCompactSupport χ) (w : Space → Space) :
    HasCompactSupport (fun x => fderiv ℝ χ x (w x)) := by
  apply (hcχ.fderiv ℝ).mono
  intro x hx
  change fderiv ℝ χ x ≠ 0
  intro hA
  apply hx
  simp [hA, _root_.zero_apply]

theorem integrable_pressure_flux {χ π : Space → ℝ} {w}
    (hχ : ContDiff ℝ ∞ χ) (hπ : ContDiff ℝ ∞ π) (hw : ContDiff ℝ ∞ w)
    (hcχ : HasCompactSupport χ) :
    Integrable (fun x => π x * fderiv ℝ χ x (w x)) :=
  ConservativeDifference.integrable_mul_test hπ.continuous
    (fluxFunction_smooth hχ hw).continuous (fluxFunction_hasCompactSupport hcχ w)

/-- The scalar compact test associated to one component of the weighted velocity. -/
def weightedComponent (χ : Space → ℝ) (w : Space → Space) (k : Fin 3) : Space → ℝ :=
  fun x => χ x * w x k

theorem weightedComponent_smooth {χ} {w}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w) k :
    ContDiff ℝ ∞ (weightedComponent χ w k) :=
  hχ.mul (component_contDiff hw k)

theorem weightedComponent_hasCompactSupport {χ}
    (hcχ : HasCompactSupport χ) w k :
    HasCompactSupport (weightedComponent χ w k) := hcχ.mul_right

theorem sum_partial_weightedComponent {χ} {w : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ x, (∑ k, partialD k w x k) = 0) x :
    (∑ k, partialD k (weightedComponent χ w k) x) = fderiv ℝ χ x (w x) := by
  calc
    (∑ k, partialD k (weightedComponent χ w k) x) =
        ∑ k, spatialPartial k (fun y => χ y • w y) x k := by
      apply Finset.sum_congr rfl
      intro k _
      change spatialPartial k (fun y => (χ y • w y) k) x = _
      exact ConservativeDifference.partial_component (hχ.smul hw) k k x
    _ = fderiv ℝ χ x (w x) := by
      simpa [hdiv x, mul_zero, add_zero] using
        LocalizedDifferenceEnergy.divergence_weighted hχ hw x

/-- The compact flux test is the sum of the differentiated component tests. -/
theorem sum_partial_realTest_weightedComponent {χ} {w : Space → Space}
    hχ hw hcχ
    (hdiv : ∀ x, (∑ k, partialD k w x k) = 0) :
    (∑ k, partialCLM k (realTest (weightedComponent χ w k)
      (weightedComponent_smooth hχ hw k) (weightedComponent_hasCompactSupport hcχ w k))) =
    realTest (fun x : Space => fderiv ℝ χ x (w x))
      (fluxFunction_smooth hχ hw) (fluxFunction_hasCompactSupport hcχ w) := by
  ext x
  simp [partialCLM_realTest, realTest_apply]
  calc
    (∑ k, ((spatialPartial k (weightedComponent χ w k) x : ℝ) : ℂ)) =
        ((∑ k, partialD k (weightedComponent χ w k) x : ℝ) : ℂ) :=
      (map_sum ofRealCLM _ _).symm
    _ = (fderiv ℝ χ x (w x) : ℂ) :=
      congrArg ofReal (sum_partial_weightedComponent hχ hw hdiv x)

/-- The sum of all canonical pressure pairings is a complex-linear functional. -/
def canonicalPressureLinear (g : Fin 3 → Fin 3 → Space → ℝ)
    (hg : ∀ i j, Integrable (g i j)) : ComplexTest →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, PressureFunctionals.pressurePairLinear i j (g i j) (hg i j)

@[simp] theorem canonicalPressureLinear_apply g
    (hg : ∀ i j, Integrable (g i j)) ψ :
    canonicalPressureLinear g hg ψ = ∑ i, ∑ j, pressurePair i j (g i j) ψ := by aesop

/-- Compact integration by parts turns the given scalar pressure-gradient
identification into the actual cutoff pressure flux. -/
theorem pressure_flux_eq_of_gradient_identification
    {π χ} {w : Space → Space} {g : Fin 3 → Fin 3 → Space → ℝ}
    (hπ : ContDiff ℝ ∞ π) hχ hw
    hcχ (hg : ∀ i j, Integrable (g i j))
    (hdiv : ∀ x, (∑ k, partialD k w x k) = 0)
    (hgrad : ∀ (k : Fin 3) (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ)
      (hcψ : HasCompactSupport ψ),
      (∫ x, partialD k π x * ψ x) =
        -(∑ i, ∑ j,
          pressurePair i j (g i j) (partialCLM k (realTest ψ hψ hcψ))).re) :
    (∫ x, π x * fderiv ℝ χ x (w x)) =
      (∑ i, ∑ j, pressurePair i j (g i j)
        (realTest (fun x : Space => fderiv ℝ χ x (w x))
          (fluxFunction_smooth hχ hw) (fluxFunction_hasCompactSupport hcχ w))).re := by
  let η : Fin 3 → ComplexTest := fun k =>
    partialCLM k (realTest (weightedComponent χ w k)
      (weightedComponent_smooth hχ hw k) (weightedComponent_hasCompactSupport hcχ w k))
  let Q : ComplexTest →ₗ[ℂ] ℂ := canonicalPressureLinear g hg
  have hA (k : Fin 3) :
      Integrable (fun x => π x * partialD k (weightedComponent χ w k) x) :=
    ConservativeDifference.integrable_mul_test hπ.continuous
      (spatial_partial_contDiff (weightedComponent_smooth hχ hw k) k).continuous
      (CompactEnergy.compact_partial (weightedComponent_hasCompactSupport hcχ w k) k)
  calc
    (∫ x, π x * fderiv ℝ χ x (w x)) =
        ∑ k, ∫ x, π x * partialD k (weightedComponent χ w k) x := (show (∫ x, π x * fderiv ℝ χ x (w x)) =
        ∑ k, ∫ x, π x * partialD k (weightedComponent χ w k) x by
            calc
              (∫ x, π x * fderiv ℝ χ x (w x)) =
                  ∫ x, ∑ k, π x * partialD k (weightedComponent χ w k) x := by
                apply integral_congr_ae
                exact Eventually.of_forall fun x => by
                  change π x * fderiv ℝ χ x (w x) =
                    ∑ k, π x * partialD k (weightedComponent χ w k) x
                  rw [← sum_partial_weightedComponent hχ hw hdiv x, Finset.mul_sum]
              _ = _ := integral_finsetSum _ (fun k _ => hA k))
    _ = ∑ k, (Q (η k)).re := Finset.sum_congr rfl (fun k _ => (fun k ↦ show (∫ x, π x * partialD k (weightedComponent χ w k) x) = (Q (η k)).re by
        simpa only [Q, canonicalPressureLinear_apply] using (neg_injective ((show (∫ x, partialD k π x * weightedComponent χ w k x) =
                -(∫ x, π x * partialD k (weightedComponent χ w k) x) by
              simpa only [mul_comm] using
                CompactEnergy.integral_mul_partial (weightedComponent_smooth hχ hw k) hπ
                  (weightedComponent_hasCompactSupport hcχ w k) k).symm.trans (hgrad k (weightedComponent χ w k)
            (weightedComponent_smooth hχ hw k) (weightedComponent_hasCompactSupport hcχ w k))))) k)
    _ = (∑ k, Q (η k)).re :=
      (map_sum reCLM (fun k => Q (η k)) Finset.univ).symm
    _ = (Q (∑ k, η k)).re :=
      congrArg re (map_sum Q η Finset.univ).symm
    _ = _ := by
      rw [(sum_partial_realTest_weightedComponent hχ hw hcχ hdiv : (∑ k, η k) =
      realTest (fun x => fderiv ℝ χ x (w x))
        (fluxFunction_smooth hχ hw) (fluxFunction_hasCompactSupport hcχ w))]
      exact congrArg re (canonicalPressureLinear_apply g hg _)

end NavierStokesR3.PressureFluxIdentity
