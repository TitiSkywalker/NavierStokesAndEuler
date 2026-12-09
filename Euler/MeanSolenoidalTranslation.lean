module

public import Euler.MeanSolenoidalSpace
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
# Translation invariance of the ordinary solenoidal projection

The nonoscillating inverse uses spatial difference quotients. These act on the
actual R³ L² space, preserve its weak divergence constraint, and commute with
the orthogonal solenoidal projection.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit
open scoped ContDiff

def translation (a : Space) : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + a)
    (measurePreserving_add_right (volume : Measure Space) a)

theorem translation_ae a u :
    translation a u =ᵐ[volume] fun x => u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

theorem translation_add a b u :
    translation a (translation b u) = translation (a + b) u := by
  apply Lp.ext
  filter_upwards [translation_ae a (translation b u),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae
      (translation_ae b u), translation_ae (a + b) u] with x hx hy hz
  rw [hx, hy, hz, add_assoc]

@[simp] theorem translation_zero u : translation 0 u = u := by
  apply Lp.ext
  filter_upwards [translation_ae 0 u] with x hx
  simpa [add_zero] using hx

theorem gradient_translated a (φ : Space → ℝ) x :
    gradient (fun y => φ (y + a)) x = gradient φ (x + a) := by simp [gradient, fderiv_comp_add_right]

theorem translation_solenoidal_mem a {u} (hu : u ∈ solenoidalSpace) :
    translation a u ∈ solenoidalSpace := by
  intro g hg
  calc
    ⟪g, translation a u⟫_ℝ =
        ⟪translation a (translation (-a) g), translation a u⟫_ℝ := by
      rw [translation_add, add_neg_cancel, translation_zero]
    _ = ⟪translation (-a) g, u⟫_ℝ := (translation a).inner_map_map _ _
    _ = 0 := hu _ ((fun a {g : L2} (hg : g ∈ gradientSpace) ↦ show translation a g ∈ gradientSpace by
        let τ := (translation a).toContinuousLinearMap
        exact (span ℝ gradientGenerators).topologicalClosure_minimal (show span ℝ gradientGenerators ≤ gradientSpace.comap τ.toLinearMap by
            apply span_le.2
            intro f hf
            exact (span ℝ gradientGenerators).le_topologicalClosure
              (subset_span ((fun {g : L2} hg ↦ show translation a g ∈ gradientGenerators by
                  obtain ⟨φ, hc, hs, hg⟩ := hg
                  refine ⟨fun x => φ (x + a), hc.comp_homeomorph (Homeomorph.addRight a),
                    hs.comp (contDiff_id.add contDiff_const), ?_⟩
                  filter_upwards [translation_ae a g,
                    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae hg]
                    with x hx hy
                  rw [hx, hy, gradient_translated]) hf)))
          (gradientSpace_closed.preimage τ.continuous) hg) (-a) hg)

/-- Ordinary Helmholtz projection commutes with every spatial translation. -/
theorem solenoidalProjection_translation a u :
    translation a (solenoidalProjection u) = solenoidalProjection (translation a u) := by
  have hA := (show solenoidalSpace.map (translation a).toLinearMap = solenoidalSpace by
      apply le_antisymm
      · rintro u ⟨v, hv, rfl⟩
        exact translation_solenoidal_mem a hv
      · intro u hu
        refine ⟨translation (-a) u, translation_solenoidal_mem (-a) hu, ?_⟩
        change translation a (translation (-a) u) = u
        simp only [translation_add, add_neg_cancel, translation_zero])
  let : (solenoidalSpace.map (translation a).toLinearMap).HasOrthogonalProjection := by
    rw [hA]
    infer_instance
  simpa [solenoidalProjection, hA] using
    (translation a).map_starProjection solenoidalSpace u

end EulerMeanSolenoidal
