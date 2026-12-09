module

public import Euler.ContinuousTimeIntegral
public import Euler.MeanPathSpatialRepresentative
public import Euler.MeanSpatialTimeDerivative
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Commuting actual spatial derivatives with the time derivative

The time integral is a fixed bounded linear map on continuous L² paths.
Differentiating its exact identity in the translation parameter therefore
commutes every spatial jet with the time integral. The resulting finite
Sobolev arrays transfer the actual time derivative to the smooth spatial
representatives.
-/

noncomputable section

namespace EulerMeanPathTimeDerivative

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeContinuousTranslation EulerContinuousTimeIntegral EulerVolterraConvolution
  EulerMeanSmoothRepresentative EulerMeanOrdinaryLift EulerCylinderSobolevSpace
  EulerSobolevPointEvaluation
open scoped ContDiff

local instance : NormedAddCommGroup L2 := inferInstance
local instance : NormedSpace ℝ L2 := inferInstance
local instance : AddCommGroup L2 := (inferInstance : NormedAddCommGroup L2).toAddCommGroup
local instance : Module ℝ L2 := (inferInstance : NormedSpace ℝ L2).toModule
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2) := inferInstance

/-- The constant path with the same initial value, as an actual bounded linear map. -/
def initialValueMap (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T,L2) →L[ℝ] C(Icc (0 : ℝ) T,L2) :=
  (const ℝ (Icc (0 : ℝ) T)).comp
    (ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T))

variable (T : ℝ) (hT : 0 ≤ T) (p q : C(Icc (0 : ℝ) T,L2))
  (hder : ∀ t,
    HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)

include hder in
/-- The exact time-integral identity holds after every actual spatial translation. -/
theorem path_integral_identity a :
    pathTranslation T a p = initialValueMap T hT (pathTranslation T a p) +
      integral T hT (pathTranslation T a q) := by
  apply ContinuousMap.ext
  intro t
  change pathTranslation T a p t = pathTranslation T a p ⟨0, le_rfl, hT⟩ +
    integral T hT (pathTranslation T a q) t
  simpa [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT ⟨le_rfl, hT⟩] using (eq_initial_add_integral T hT (pathTranslation T a q)
        (extendPath T hT (pathTranslation T a p)) (fun t ↦ ((translation a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (hder t) : HasDerivWithinAt (extendPath T hT (pathTranslation T a p))
            (pathTranslation T a q t) (Icc (0 : ℝ) T) t)) t)

variable (hp : ContDiff ℝ ∞ (fun a => pathTranslation T a p))
  (hq : ContDiff ℝ ∞ (fun a => pathTranslation T a q))

include hder hp hq in
/-- Every genuine spatial jet satisfies the same exact bounded time-integral identity. -/
theorem spatialJetPath_integral_identity n v :
    iteratedFDeriv ℝ n (fun a => pathTranslation T a p) 0 v =
      initialValueMap T hT (iteratedFDeriv ℝ n (fun a => pathTranslation T a p) 0 v) +
      integral T hT (iteratedFDeriv ℝ n (fun a => pathTranslation T a q) 0 v) := by
  let P := fun a => pathTranslation T a p
  let Q := fun a => pathTranslation T a q
  let K := initialValueMap T hT
  let J := integral (E := L2) T hT
  exact (congrArg (fun g => iteratedFDeriv ℝ n g 0 v) (funext (path_integral_identity T hT p q hder ·) : P = (K ∘ P)+(J ∘ Q))).trans ((congrArg (fun D => D v)
      (iteratedFDeriv_add_apply (x := (0 : Space))
        ((K.contDiff.comp hp : ContDiff ℝ ∞ (K ∘ P)).contDiffAt.of_le (by simp)) ((J.contDiff.comp hq : ContDiff ℝ ∞ (J ∘ Q)).contDiffAt.of_le (by simp)))).trans (congrArg₂ (fun x y => x+y) (congrArg (fun D => D v)
      (K.iteratedFDeriv_comp_left (x := (0 : Space)) hp.contDiffAt (by simp))) (congrArg (fun D => D v)
      (J.iteratedFDeriv_comp_left (x := (0 : Space)) hq.contDiffAt (by simp)))))

include hder hp hq in
/-- Every actual spatial jet has the time derivative obtained by differentiating q. -/
theorem spatialJetPath_hasDerivWithinAt n v t :
    HasDerivWithinAt
      (extendPath T hT (iteratedFDeriv ℝ n (fun a => pathTranslation T a p) 0 v))
      (iteratedFDeriv ℝ n (fun a => pathTranslation T a q) 0 v t) (Icc (0 : ℝ) T) t := by
  let P := iteratedFDeriv ℝ n (fun a => pathTranslation T a p) 0 v
  let Q := iteratedFDeriv ℝ n (fun a => pathTranslation T a q) 0 v
  rw [(show extendPath T hT P =
      fun r => P ⟨0, le_rfl, hT⟩+extendPath T hT (integral T hT Q) r by
      funext r
      apply congrArg (fun f => f (projIcc 0 T hT r)) (spatialJetPath_integral_identity T hT p q hder hp hq n v : P = initialValueMap T hT P + integral T hT Q))]
  exact ((integral_hasDerivWithinAt T hT Q t).const_add (P ⟨0, le_rfl, hT⟩))

theorem hasDerivWithinAt_submodule_iff {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) f (v : S) U (t : ℝ) :
    HasDerivWithinAt f v U t ↔ HasDerivWithinAt (fun s => (f s : E)) (v : E) U t := by simp [hasDerivWithinAt_iff_tendsto]

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

include hder hp hq in
/-- The complete finite Sobolev array has the actual time derivative; no
separate mixed-jet assumption is needed. -/
theorem ordinarySobolev_hasDerivWithinAt k t :
    HasDerivWithinAt
      (fun r => ordinarySobolev k (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)))
      (ordinarySobolev k (q t) (pathTranslation_evaluation_contDiff T q hq t))
      (Icc (0 : ℝ) T) t := by
  apply (hasDerivWithinAt_submodule_iff (sobolevSubspace 1 k).toSubmodule _ _ _ _).2
  apply hasDerivWithinAt_pi.2
  intro w
  simpa [ordinarySobolev_coordinate, extendPath,
    path_orbit_tensor_evaluation T p hp, path_orbit_tensor_evaluation T q hq,
    compContinuousMultilinearMap_coe, ContinuousMap.evalCLM_apply,
    Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using (ordinaryLift.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
        (spatialJetPath_hasDerivWithinAt T hT p q hder hp hq w.1.val (coordinateTuple w.2) t))

include hder hp hq in
/-- The smooth ordinary-space representative has the actual classical time
derivative represented by q, including within-interval endpoint derivatives. -/
theorem representative_hasDerivWithinAt t x :
    HasDerivWithinAt
      (fun r => representative (extendPath T hT p r)
        (pathTranslation_evaluation_contDiff T p hp (projIcc 0 T hT r)) x)
      (representative (q t) (pathTranslation_evaluation_contDiff T q hq t) x)
      (Icc (0 : ℝ) T) t := by
  convert ((pointEvaluation 1 (x, 0)).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
      (ordinarySobolev_hasDerivWithinAt T hT p q hder hp hq 3 t)) using 1
  · rfl
  · rfl
  · rfl
  · funext r
    exact (pointEvaluation_ordinary _ _ _).symm
  · exact (pointEvaluation_ordinary _ _ _).symm

end EulerMeanPathTimeDerivative
