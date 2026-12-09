module

public import Euler.MeanSolenoidalTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Submodule

@[expose] public section

/-!
Actual spatial reflection on ordinary R³ L².  Reflection preserves the
closed gradient and solenoidal spaces and commutes with the genuine Helmholtz
projection.  The scalar test is reflected with a minus sign so its gradient
has the same pullback as an ordinary vector field.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff

theorem measurePreserving_reflection :
    MeasurePreserving (fun x => -x) (volume : Measure Space) volume :=
  Measure.measurePreserving_neg volume

def reflection : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => -x) measurePreserving_reflection

theorem reflection_ae u : reflection u =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_reflection

@[simp] theorem reflection_involutive u : reflection (reflection u) = u := by
  apply Lp.ext
  filter_upwards [reflection_ae (reflection u),
    measurePreserving_reflection.quasiMeasurePreserving.ae (reflection_ae u)] with x hx hy
  rw [hx, hy, neg_neg]

/-- The two signs in the derivative of `-f(-x)` cancel. -/
theorem fderiv_neg_reflect {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (hf : Differentiable ℝ f) x :
    fderiv ℝ (fun y => -f (-y)) x = fderiv ℝ f (-x) := by
  have hh := (((hf (-x)).hasFDerivAt : HasFDerivAt f (fderiv ℝ f (-x)) ((-id) x)).comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg).neg
  rw [(show -((fderiv ℝ f (-x)).comp (-(ContinuousLinearMap.id ℝ Space))) =
      fderiv ℝ f (-x) by
      ext v
      simp)] at hh
  apply hh.fderiv

theorem reflection_solenoidal_mem {u} (hu : u ∈ solenoidalSpace) :
    reflection u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, reflection u⟫_ℝ = ⟪reflection (reflection g), reflection u⟫_ℝ := by
      rw [reflection_involutive]
    _ = ⟪reflection g, u⟫_ℝ := reflection.inner_map_map _ _
    _ = 0 := hu _ ((fun {g : L2} hg ↦ show reflection g ∈ gradientSpace by
        let ρ := reflection.toContinuousLinearMap
        exact (span ℝ gradientGenerators).topologicalClosure_minimal (show span ℝ gradientGenerators ≤ gradientSpace.comap ρ.toLinearMap by
            apply span_le.2
            intro f hf
            exact (span ℝ gradientGenerators).le_topologicalClosure
              (subset_span ((fun {g : L2} hg ↦ show reflection g ∈ gradientGenerators by
                  obtain ⟨φ, hc, hs, hg⟩ := hg
                  refine ⟨fun x => -φ (-x), (hc.comp_homeomorph (Homeomorph.neg Space)).neg,
                    (hs.comp contDiff_id.neg).neg, ?_⟩
                  filter_upwards [reflection_ae g,
                    measurePreserving_reflection.quasiMeasurePreserving.ae hg] with x hx hy
                  rw [hx, hy, (fun (φ : Space → ℝ) hφ x ↦ show gradient (fun y => -φ (-y)) x = gradient φ (-x) by simp [gradient, fderiv_neg_reflect φ hφ]) φ (hs.differentiable (by simp))]) hf)))
          (gradientSpace_closed.preimage ρ.continuous) hg) hg)

end EulerMeanSolenoidal
