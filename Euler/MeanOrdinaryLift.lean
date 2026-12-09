module

public import Euler.MeanTimeTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Prod
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! An isometric embedding of ordinary R³ L² into the angle-independent part of the unit cylinder. -/

noncomputable section

namespace EulerMeanOrdinaryLift

open MeasureTheory EulerSmoothLimit EulerMeanSolenoidal EulerLiftedGradientSpace
  EulerMetricTransport
open scoped ContDiff

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

local instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
  constructor
  simp [AddCircle.measure_univ, ENNReal.ofReal_one]

theorem ordinaryProjection_measurePreserving :
    MeasurePreserving (Prod.fst : LiftDomain 1 → Space) (liftMeasure 1) volume :=
  measurePreserving_fst

/-- The added angle has mass one, so this is a genuine L² isometry. -/
def ordinaryLift : L2 →ₗᵢ[ℝ] LiftL2 1 :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst ordinaryProjection_measurePreserving

theorem ordinaryLift_ae u :
    ordinaryLift u =ᵐ[liftMeasure 1] fun x => u x.1 :=
  Lp.coeFn_compMeasurePreserving u ordinaryProjection_measurePreserving

/-- Every cylinder translation acts through its actual spatial component on this embedding. -/
theorem ordinaryLift_translation a u :
    EulerLiftedGradientSpace.translation 1 a (ordinaryLift u) =
      ordinaryLift (EulerMeanSolenoidal.translation a.1 u) := by
  apply Lp.ext
  filter_upwards [EulerLiftedGradientSpace.translation_ae 1 a (ordinaryLift u),
    (measurePreserving_translation 1 a).quasiMeasurePreserving.ae (ordinaryLift_ae u),
    ordinaryLift_ae (EulerMeanSolenoidal.translation a.1 u),
    ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae
      (EulerMeanSolenoidal.translation_ae a.1 u)] with x h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄]
  rfl

/-- Fubini selects a genuine spatial representative from a smooth representative of the lift. -/
theorem exists_smooth_of_lift u (g : LiftDomain 1 → Space)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift 1 g x))
    (hrep : (ordinaryLift u : LiftDomain 1 → Space) =ᵐ[liftMeasure 1] g) :
    ∃ f, ContDiff ℝ ∞ f ∧ (u : Space → Space) =ᵐ[volume] f := by
  obtain ⟨θ, hθ⟩ := (Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ((ordinaryLift_ae u).symm.trans hrep : (fun x => u x.1) =ᵐ[liftMeasure 1] g) : ∀ᵐ z
      ∂(volume : Measure (AddCircle (1 : ℝ))).prod (volume : Measure Space),
      u z.2 = g (z.2, z.1)) : ∀ᵐ θ ∂volume,
      (u : Space → Space) =ᵐ[volume] fun x => g (x, θ)).exists
  have smooth_angle_slice 
   (θ : AddCircle (1 : ℝ)) :
   ContDiff ℝ ∞ (fun x => g (x, θ)) := by
    simpa [Function.comp_def, localFieldLift] using (hg (0, θ)).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ (fun x => (x, (0 : ℝ))))
  exact ⟨fun x => g (x, θ), smooth_angle_slice θ, hθ⟩

end EulerMeanOrdinaryLift
