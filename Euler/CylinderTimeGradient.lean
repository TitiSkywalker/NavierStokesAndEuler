module

public import Euler.CylinderTimeWords
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Time regularity of the full genuine covering derivative, reconstructed from its four directions. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerMetricTransport EulerTransportDerivatives EulerCylinderCoordinates EulerCylinderSobolev
  EulerLpCylinderTranslation EulerVolterraConvolution EulerLiftedWeakDerivative
open scoped ContDiff

def tangentCoordinate (i : Fin 4) : LiftTangent →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp coordinateEquiv.symm.toContinuousLinearMap

def fromCoordinates : (Fin 4 → Space) →L[ℝ] (LiftTangent →L[ℝ] Space) :=
  ∑ i, (smulRightL ℝ LiftTangent Space (tangentCoordinate i)).comp
    (proj i)

variable (P : ℝ) [Fact (0 < P)]

theorem pointField_fderiv_joint_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K,LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p)) :
    Continuous (fun z : K × LiftDomain P => fieldFDeriv P (pointField P p hp z.1) z.2) := by
  simpa [Function.comp_def, (fun D ↦ show fromCoordinates (fun i => D (standardDirection i)) = D by
      apply ContinuousLinearMap.ext
      intro v
      rw [(fun u v ↦ show fromCoordinates u v = ∑ i, (coordinateEquiv.symm v i) • u i by simp [fromCoordinates, tangentCoordinate])]
      calc
        _ = D (∑ i, (coordinateEquiv.symm v i) • standardDirection i) := by
          simp [map_sum, map_smul]
        _ = D v := congrArg D ((fun v ↦ show (∑ i, (coordinateEquiv.symm v i) • standardDirection i) = v by
            change (∑ i, (coordinateEquiv.symm v i) • coordinateEquiv (EuclideanSpace.single i (1 : ℝ))) = v
            simp_rw [← map_smul]
            rw [← map_sum, (show (∑ i, (coordinateEquiv.symm v i) • EuclideanSpace.single i (1 : ℝ)) =
                coordinateEquiv.symm v by
                ext i
                simp [Pi.single_apply]), ContinuousLinearEquiv.apply_symm_apply]) v))] using fromCoordinates.continuous.comp (show Continuous (fun z : K × LiftDomain P =>
      fun i => fieldFDeriv P (pointField P p hp z.1) z.2 (standardDirection i)) by
                apply continuous_pi
                intro i
                exact pointField_word_joint_continuous P p hp 1 (fun _ => i))

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))
  (hd : ∀ t, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

end EulerCylinderSmoothOrbit
