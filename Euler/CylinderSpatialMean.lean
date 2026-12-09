module

public import Euler.CylinderSpatialEmbedding
public import Euler.CylinderAngleAverage
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.InnerProductSpace.Adjoint
open Fact

@[expose] public section

/-! A genuine bounded cylinder-to-spatial mean, defined by the adjoint of constant extension. -/

noncomputable section

namespace EulerCylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSpatialEmbedding EulerCylinderAngleAverage

variable (P : ℝ) [Fact (0 < P)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem embedding_translate a (u : SpatialL2 V) :
    translate P a (embedding P u) = embedding P (EulerLpTranslation.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [translate_ae P a (embedding P u),
    (measurePreserving_translation P (coveringMap P a)).quasiMeasurePreserving.ae (lift_ae P u),
    lift_ae P (EulerLpTranslation.translation a.1 u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Space))
      (ν := (volume : Measure (AddCircle P)))).ae (EulerLpTranslation.translation_ae a.1 u)]
      with z ht hu he hs
  change (translate P a (embedding P u)) z = (embedding P (EulerLpTranslation.translation a.1 u)) z
  rw [ht]
  simp [embedding_apply]
  simp only [hu, he, hs]
  rfl

def mean : CylinderL2 P V →L[ℝ] SpatialL2 V := P⁻¹ • (embedding P).adjoint

@[simp] theorem mean_apply (u : CylinderL2 P V) :
    mean P u = P⁻¹ • (embedding P).adjoint u := rfl

theorem mean_norm : ‖mean (V := V) P‖ ≤ P⁻¹*Real.sqrt P := by
  change ‖P⁻¹ • (embedding (V := V) P).adjoint‖ ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (out : 0 < P)), LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left (embedding_norm P) (inv_nonneg.2 (le_of_lt (out : 0 < P)))

theorem mean_embedding (u : SpatialL2 V) : mean P (embedding P u) = u := by
  apply ext_inner_right ℝ
  intro v
  simp only [mean_apply, real_inner_smul_left, adjoint_inner_left, embedding_inner, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (out : 0 < P)), one_mul]

/-- The bounded mean commutes with actual spatial translations and removes angular translations. -/
theorem mean_translate a (u : CylinderL2 P V) :
    mean P (translate P a u) = EulerLpTranslation.translation a.1 (mean P u) := by
  apply ext_inner_right ℝ
  intro v
  rw [mean_apply, real_inner_smul_left, adjoint_inner_left,
    (fun a (u v : CylinderL2 P V) ↦ show inner ℝ (translate P a u) v = inner ℝ u (translate P (-a) v) by
        have h := (translate P a).inner_map_map u (translate P (-a) v)
        simp only [translate_add, add_neg_cancel, translate_zero] at h
        exact h), embedding_translate, (fun a (u v : SpatialL2 V) ↦ show inner ℝ (EulerLpTranslation.translation a u) v =
        inner ℝ u (EulerLpTranslation.translation (-a) v) by
        have h := (EulerLpTranslation.translation a).inner_map_map u (EulerLpTranslation.translation (-a) v)
        simp only [EulerLpTranslation.translation_add, add_neg_cancel, EulerLpTranslation.translation_zero] at h
        exact h)]
  change P⁻¹*inner ℝ u (embedding P (EulerLpTranslation.translation (-a.1) v)) =
    inner ℝ (P⁻¹ • (embedding P).adjoint u) (EulerLpTranslation.translation (-a.1) v)
  simp only [real_inner_smul_left, adjoint_inner_left]

/-- Averaging over the angular translations does not change the actual spatial mean. -/
theorem mean_average (u : CylinderL2 P V) : mean P (average P u) = mean P u := by
  change mean P (P⁻¹ • (∫ s in (0 : ℝ)..P, angleCurve P u s)) = _
  rw [map_smul, ← (mean (V := V) P).intervalIntegral_comp_comm
    ((angleCurve_continuous P u).intervalIntegrable 0 P)]
  rw [(show (fun s => mean P (angleCurve P u s)) = fun _ => mean P u by
      funext s
      change mean P (translate P (0,s) u) = _
      simp only [mean_translate, EulerLpTranslation.translation_zero]), intervalIntegral.integral_const]
  simp only [sub_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt (out : 0 < P)), one_smul]

end EulerCylinderSpatialMean
