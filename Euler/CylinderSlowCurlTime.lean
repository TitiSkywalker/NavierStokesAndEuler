module

public import Euler.LpCylinderFullTime
public import Euler.CylinderSlowCurlBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Actual within-time differentiation and bounds for the constructed slow-curl path. -/

noncomputable section

namespace EulerCylinderSlowCurl

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerMeanCoefficients EulerPacketPiola EulerParameterWordGevrey EulerGevrey
  EulerVolterraConvolution EulerCylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)] (T : ℝ) (hT : 0 ≤ T)
  (G G₁ : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
  (hG : ContDiff ℝ ∞ (translateCoefficientPath G))
  (hG₁ : ContDiff ℝ ∞ (translateCoefficientPath G₁))
  (p f : C(Icc (0 : ℝ) T,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a => pathTranslate P a f))

def derivative : C(Icc (0 : ℝ) T,LiftL2 P) := path P G₁ p + path P G f

include hG hG₁ hp hf in
theorem derivative_orbit :
    ContDiff ℝ ∞ (fun a => pathTranslate P a (derivative P T G G₁ p f)) := by
  simp [derivative, map_add]
  apply (path_orbit P G₁ hG₁ p hp).add (path_orbit P G hG f hf)

local instance instNormedAddCommGroupContinuousLinearMapRealIdSpace_CylinderSlowCurlTime : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdSpace_CylinderSlowCurlTime : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionSpaceContinuousLinearMapRealId_CylinderSlowCurlTime : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionSpaceContinuousLinearMapId_CylinderSlowCurlTime : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

variable
  (hGt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y,
    HasDerivWithinAt (extendPath T hT G · y)
      (extendPath T hT G₁ t y) (Icc (0 : ℝ) T) t)
  (hd : ∀ t, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hp hf hGt hd in
theorem path_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath T hT (path P G p))
      (derivative P T G G₁ p f t) (Icc (0 : ℝ) T) t := by
  have hA (i : Fin 3) : HasDerivWithinAt (extendPath T hT (term P G p i))
      (term P G₁ p i t + term P G f i t) (Icc (0 : ℝ) T) t :=
    fullProduct_hasDerivWithinAt P T hT (curlCoefficientPath i G) (curlCoefficientPath i G₁)
      ((fun i r hr y ↦ ((curlCoefficient i).hasFDerivAt.comp_hasDerivWithinAt r (hGt r hr y) : HasDerivWithinAt (extendPath T hT (curlCoefficientPath i G) · y)
        (extendPath T hT (curlCoefficientPath i G₁) r y) (Icc (0 : ℝ) T) r)) i) (derivativePath P p i.succ) (derivativePath P f i.succ)
      (wordPath_hasDerivWithinAt P T hT p f hp hf hd (fun _ => i.succ)) t
  convert (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hA i)) using 1
  · rfl
  · rfl
  · rfl
  simp [derivative, path, Finset.sum_add_distrib]

include hG hG₁ hp hf in
/-- The true curl time derivative retains the same radius and one spatial shift. -/
theorem derivative_block_bound q Rc C R D
    (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hbG : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G) a‖ ≤ C*majorant Rc 0 n)
    (hbG₁ : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath G₁) a‖ ≤ C*majorant Rc 0 n)
    d
    (hbp : ∀ n, block standardDirection q (fun a => pathTranslate P a p) n 0 ≤
      D*majorant R d n)
    (hbf : ∀ n, block standardDirection q (fun a => pathTranslate P a f) n 0 ≤
      D*majorant R d n) n :
    block standardDirection q (fun a => pathTranslate P a (derivative P T G G₁ p f)) n 0 ≤
      (18*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n := by
  rw [(show (fun a => pathTranslate P a (derivative P T G G₁ p f)) =
      (fun a => pathTranslate P a (path P G₁ p)) +
        (fun a => pathTranslate P a (path P G f)) by
      funext a
      apply map_add (pathTranslate P a) _ _)]
  calc
    _ ≤ block standardDirection q (fun a => pathTranslate P a (path P G₁ p)) n 0 +
        block standardDirection q (fun a => pathTranslate P a (path P G f)) n 0 :=
      block_add_le standardDirection q _ _ (path_orbit P G₁ hG₁ p hp) (path_orbit P G hG f hf) n 0
    _ ≤ (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n +
        (9*sobolevCoefficientAmplitude (Fin 4) q Rc C*D)*majorant R (d+1) n :=
      add_le_add (path_block_bound P G₁ hG₁ p hp q Rc C R D hRc hC hD hR hbG₁ d hbp n)
        (path_block_bound P G hG f hf q Rc C R D hRc hC hD hR hbG d hbf n)
    _ = _ := by ring

end EulerCylinderSlowCurl
