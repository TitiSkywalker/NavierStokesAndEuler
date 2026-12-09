module

public import Euler.CylinderOrbitSobolev
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
open Fin

@[expose] public section

/-!
# Exact classical mixed-word norms of the reconstructed cylinder field

The actual classical spatial/angular derivatives represent the exact L²
translation words. Consequently the fixed-Hq external-word sum equals the
block used by the inverse estimate, with no alphabet factor or radius loss.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerPressureSpatialRegularity EulerMetricTransport EulerStrongSmoothJet EulerParameterWordGevrey
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- The actual strong L² derivative for an ordered mixed word. -/
def strongWord (u : LiftL2 period) {n : ℕ} (w : Fin n → Fin 4) : LiftL2 period :=
  wordDerivative standardDirection (fun a => translate period a u) w 0

@[simp] theorem strongWord_zero u (w : Fin 0 → Fin 4) : strongWord period u w = u := by simp [strongWord, wordDerivative_zero, translate_zero]

/-- A strong word is the actual mixed derivative at each translated label. -/
theorem strongWord_translation u (hu : SmoothOrbit period u)
    {n} (w : Fin n → Fin 4) a :
    translate period a (strongWord period u w) =
      wordDerivative standardDirection (fun b => translate period b u) w a := by
  induction n generalizing u with
  | zero => simp [strongWord_zero,wordDerivative_zero]
  | succ n ih =>
    rw [(show strongWord period u w =
        strongWord period (orbitDerivative period u (standardDirection (w (last n)))) (init w) by
        simpa [snoc_init_self] using (fun {n : ℕ} (w : Fin n → Fin 4) i ↦ show strongWord period u (snoc w i) = strongWord period (orbitDerivative period u (standardDirection i)) w by
            unfold strongWord
            simp only [wordDerivative_snoc standardDirection _ hu w i 0, (funext (fun a => (orbitDerivative_translation period u hu (standardDirection i) a).symm) : directional standardDirection (fun a => translate period a u) i = fun a => translate period a (orbitDerivative period u (standardDirection i)))]) (init w) (w (last n))),ih _ (orbitDerivative_smooth period u hu _) (init w)]
    simpa [snoc_init_self,(funext (fun b => (orbitDerivative_translation period u hu _ b).symm) : directional standardDirection (fun b => translate period b u) (w (last n)) =
        fun b => translate period b (orbitDerivative period u (standardDirection (w (last n)))))] using
      (wordDerivative_snoc standardDirection (fun b => translate period b u) hu
        (init w) (w (last n)) a).symm

/-- Every strong word has its genuine smooth full mixed orbit. -/
theorem strongWord_smooth u (hu : SmoothOrbit period u)
    {n} (w : Fin n → Fin 4) : SmoothOrbit period (strongWord period u w) := by
  change ContDiff ℝ ∞ _
  rw [(funext (strongWord_translation period u hu w) : (fun a => translate period a (strongWord period u w)) =
      wordDerivative standardDirection (fun a => translate period a u) w)]
  exact wordDerivative_contDiff standardDirection _ hu w

/-- The genuine strong word represents the literal classical cylinder derivative. -/
theorem strongWord_ae u hu
    {n} (w : Fin n → Fin 4) :
    (strongWord period u w : LiftDomain period → Space) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (representative period u hu) := by
  have h := jet_word_ae period (le_refl n) u (spatialJet period n u hu) w
    (representative period u hu) (representative_ae period u hu) (representative_smooth period u hu)
  rw [spatialJet_word period n n (le_refl n)] at h
  exact h

/-- The actual classical Hq norm is exactly the finite mixed-word base sum. -/
theorem classicalBaseSize_eq q u hu :
    liftSobolevNorm period q (representative period u hu) =
      baseSize standardDirection q (fun a => translate period a u) 0 := by
  rw [← jet_sobolevNorm_eq period u (spatialJet period q u hu) (representative period u hu)
    (representative_ae period u hu) (representative_smooth period u hu)]
  exact spatialJet_norm period q u hu

/-- The source's actual fixed-Hq external-word sum, on the literal classical field. -/
def classicalBlockSize (q : ℕ) (u : LiftL2 period) (hu : SmoothOrbit period u) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm period q
    (iteratedFieldDerivative period w (representative period u hu))

/-- Exact norm identification, with no dimension factor and no radius enlargement. -/
theorem classicalBlockSize_eq q u hu n :
    classicalBlockSize period q u hu n =
      block standardDirection q (fun a => translate period a u) n 0 := by
  unfold classicalBlockSize block
  apply sum_congr rfl
  intro w _
  rw [← (fun u hu
      {n : ℕ} (w : Fin n → Fin 4) ↦ show representative period (strongWord period u w) (strongWord_smooth period u hu w) =
        iteratedFieldDerivative period w (representative period u hu) by
      apply Measure.eq_of_ae_eq
        ((representative_ae period _ (strongWord_smooth period u hu w)).symm.trans (strongWord_ae period u hu w))
      · simp [smoothField_continuous, representative_smooth]
      · exact smoothField_continuous period _
          (iteratedFieldDerivative_smooth period w _ (representative_smooth period u hu))) u hu w,classicalBaseSize_eq]
  exact congrArg (fun g => baseSize standardDirection q g 0)
    (funext (strongWord_translation period u hu w))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Time evaluation is a contraction, including for the full actual mixed-word Hq norm. -/
theorem path_classicalBlockSize_le q (p : C(K,LiftL2 period))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate period a p))
    t n :
    classicalBlockSize period q (p t) (path_evaluation_smooth period p hp t) n ≤
      block standardDirection q (fun a => pathTranslate period a p) n 0 := by
  simp only [classicalBlockSize_eq]
  exact (block_comp_clm_le standardDirection q
      (ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period)
      (fun a => pathTranslate period a p) hp n 0).trans ((mul_le_mul_of_nonneg_right (show ‖(ContinuousMap.evalCLM ℝ t : C(K,LiftL2 period) →L[ℝ] LiftL2 period)‖ ≤ 1 by
      apply opNorm_le_bound _ zero_le_one
      intro f
      simpa [one_mul,ContinuousMap.evalCLM_apply] using f.norm_coe_le_norm t)
    (block_nonneg standardDirection q _ n 0)).trans_eq (one_mul _))

end EulerCylinderSmoothOrbit
