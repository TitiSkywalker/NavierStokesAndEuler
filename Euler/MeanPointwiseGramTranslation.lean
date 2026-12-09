module

public import Euler.MeanGramTranslation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-!
# Ordinary spatial covariance of the mean Gram inverse

These identities act at one actual time slice in ordinary solenoidal L².
They identify the continuous acceleration family with translation of the
original acceleration, including endpoint time values.
-/

noncomputable section

namespace EulerMeanPointwiseGramTranslation

open InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerTransverseGramInverse

theorem frame_translation a F v :
    ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
      translation a ((F.comp solenoidalSpace.subtypeL) v) :=
  translateOperator_translation a F (v : L2)

theorem frameAdjoint_translation a F f :
    ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint (translation a f) =
      solenoidalTranslation a ((F.comp solenoidalSpace.subtypeL).adjoint f) := by
  apply (fun a (x y : solenoidalSpace)
      (h : ∀ v, ⟪x,solenoidalTranslation a v⟫_ℝ = ⟪y,solenoidalTranslation a v⟫_ℝ) ↦ show x = y by
      apply ext_inner_right ℝ
      intro v
      simpa [solenoidalTranslation_add, add_neg_cancel, solenoidalTranslation_zero] using
        h (solenoidalTranslation (-a) v)) a
  intro v
  exact (adjoint_inner_left ((translateOperator a F).comp solenoidalSpace.subtypeL)
      (solenoidalTranslation a v) (translation a f)).trans
    ((congrArg (fun z => ⟪translation a f,z⟫_ℝ) (frame_translation a F v)).trans
      (((translation a).inner_map_map f ((F.comp solenoidalSpace.subtypeL) v)).trans
        ((adjoint_inner_left (F.comp solenoidalSpace.subtypeL) v f).symm.trans
          ((solenoidalTranslation a).inner_map_map ((F.comp solenoidalSpace.subtypeL).adjoint f) v).symm)))

theorem translated_lower a F c
    (hF : ∀ v, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    v :
    c*‖v‖^2 ≤ ‖((translateOperator a F).comp solenoidalSpace.subtypeL) v‖^2 := by
  have h := hF (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤ ‖F (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F (translation (-a) (v : L2)))‖^2
  simpa [LinearIsometry.norm_map] using h

/-- The actual one-time acceleration operator from the strong mean equation. -/
def acceleration (F F₁ : L2 →L[ℝ] L2) (c : ℝ) (hc : 0 < c)
    (hF : ∀ v, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    (v : solenoidalSpace) (f : L2) : solenoidalSpace :=
  gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF
    ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2)))

/-- Simultaneously translating all data gives the actual translated acceleration. -/
theorem acceleration_translation a F F₁ c hc
    (hF : ∀ v, c*‖v‖^2 ≤ ‖(F.comp solenoidalSpace.subtypeL) v‖^2)
    v f :
    acceleration (translateOperator a F) (translateOperator a F₁) c hc
        (translated_lower a F c hF) (solenoidalTranslation a v) (translation a f) =
      solenoidalTranslation a (acceleration F F₁ c hc hF v f) := (congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
      c hc (translated_lower a F c hF)) ((congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint (show translation a f-(2 : ℝ) • translateOperator a F₁ (solenoidalTranslation a v : L2) =
            translation a (f-(2 : ℝ) • F₁ (v : L2)) by
            exact (congrArg (fun z : L2 => translation a f-(2 : ℝ) • z)
              (translateOperator_translation a F₁ (v : L2))).trans
                (((translation a).map_sub f ((2 : ℝ) • F₁ (v : L2))).trans
                  (congrArg (fun z : L2 => translation a f-z) ((translation a).map_smul (2 : ℝ) _))).symm)).trans
          (frameAdjoint_translation a F (f-(2 : ℝ) • F₁ (v : L2))))).trans
    ((fun (g : solenoidalSpace) ↦ show gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL) c hc
   (translated_lower a F c hF) (solenoidalTranslation a g) =
   solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g) by
        exact (congrArg (gramInverse ((translateOperator a F).comp solenoidalSpace.subtypeL)
            c hc (translated_lower a F c hF)) (((fun (v : solenoidalSpace) ↦ ((congrArg ((translateOperator a F).comp solenoidalSpace.subtypeL).adjoint
                   (frame_translation a F v)).trans
                     (frameAdjoint_translation a F ((F.comp solenoidalSpace.subtypeL) v)) : gram ((translateOperator a F).comp solenoidalSpace.subtypeL) (solenoidalTranslation a v) =
                solenoidalTranslation a (gram (F.comp solenoidalSpace.subtypeL) v))) (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)).trans
                 (congrArg (solenoidalTranslation a) (gram_inverse_apply (F.comp solenoidalSpace.subtypeL) c hc hF g)))).symm.trans (inverse_gram_apply ((translateOperator a F).comp solenoidalSpace.subtypeL)
          c hc (translated_lower a F c hF)
          (solenoidalTranslation a (gramInverse (F.comp solenoidalSpace.subtypeL) c hc hF g)))) ((F.comp solenoidalSpace.subtypeL).adjoint (f-(2 : ℝ) • F₁ (v : L2))))

end EulerMeanPointwiseGramTranslation
