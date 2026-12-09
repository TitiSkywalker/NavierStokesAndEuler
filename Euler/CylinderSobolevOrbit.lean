module

public import Euler.HilbertProductSubspaceRetraction
public import Euler.CylinderPathWords
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Smoothness of the actual translated continuous Sobolev path

The finite Sobolev array consists of genuine derivative words of the given
L² orbit. A bounded retraction of the closed compatible-array space proves
its smoothness in the complete Hq path norm. It is used qualitatively only.
-/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSobolevSpace EulerLpCylinderTranslation EulerParameterWordGevrey
  EulerHilbertProductSubspace EulerCylinderSobolev
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]

def sobolevPathTranslate (q : ℕ) (a : LiftTangent) :
    C(K,SobolevSpace P q) →L[ℝ] C(K,SobolevSpace P q) :=
  (sobolevTranslation P q (coveringMap P a)).compLeftContinuous ℝ K

def sobolevOrbit (q : ℕ) (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) (a : LiftTangent) :
    C(K,SobolevSpace P q) := sobolevPathTranslate P q a (sobolevPath P q p hp)

@[simp] theorem sobolevOrbit_value q (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    a t : value P (sobolevOrbit P q p hp a t) = pathTranslate P a p t := by
  change translation P (coveringMap P a) (value P (sobolevPath P q p hp t)) = _
  simp only [sobolevPath_value]
  rfl

theorem sobolevOrbit_coordinate q (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
    a t w :
    (sobolevOrbit P q p hp a t).val w =
      wordDerivative standardDirection (fun b => pathTranslate P b p) w.2 a t := by
  change translate P a ((sobolevPath P q p hp t).val w) = _
  rw [(show (sobolevPath P q p hp t).val w = wordPath P p w.2 t by
      exact (sobolev_coordinate P q (p t) (path_evaluation_smooth P p hp t) w).trans
        (path_word_evaluation P p hp w.2 t))]
  exact congrArg (fun z => z t) (wordPath_translation P p hp w.2 a)

def assembleSobolevPath (q : ℕ) :
    (SobolevWord q → C(K,LiftL2 P)) →L[ℝ] C(K,SobolevSpace P q) :=
  ((retraction (sobolevSubspace P q)).compLeftContinuous ℝ K).comp packPaths

/-- Actual L² orbit smoothness promotes to every fixed complete Sobolev path space. -/
theorem sobolevOrbit_contDiff q (p : C(K,LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) :
    ContDiff ℝ ∞ (sobolevOrbit P q p hp) := by
  rw [(funext ((fun q p
      hp a ↦ show sobolevOrbit P q p hp a = assembleSobolevPath P q
        (fun w => wordDerivative standardDirection (fun b => pathTranslate P b p) w.2 a) by
        apply ContinuousMap.ext
        intro t
        change sobolevOrbit P q p hp a t = retraction (sobolevSubspace P q) _
        exact ((congrArg (retraction (sobolevSubspace P q)) (show packPaths (fun w =>
              wordDerivative standardDirection (fun b => pathTranslate P b p) w.2 a) t =
            (sobolevOrbit P q p hp a t).val by
            funext w
            simp only [packPaths_apply]
            exact (sobolevOrbit_coordinate P q p hp a t w).symm)).trans
          (retraction_subtype (sobolevSubspace P q) (sobolevOrbit P q p hp a t))).symm) q p hp) : sobolevOrbit P q p hp = fun a => assembleSobolevPath P q
      (fun w => wordDerivative standardDirection (fun b => pathTranslate P b p) w.2 a))]
  apply (contDiff (𝕜 := ℝ) (n := ∞)
    (E := SobolevWord q → C(K,LiftL2 P)) (F := C(K,SobolevSpace P q)) (assembleSobolevPath P q)).comp
  apply contDiff_pi.2
  intro w
  apply wordDerivative_contDiff standardDirection (fun b => pathTranslate P b p) hp w.2

end EulerCylinderSmoothOrbit
