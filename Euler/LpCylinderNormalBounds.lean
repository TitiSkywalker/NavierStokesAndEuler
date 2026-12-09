module

public import Euler.ParameterSobolevOperations
public import Euler.LpCylinderRectangularRegularity
public import Aesop.BuiltinRules
public import Init.Core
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

/-! Actual normal pressure residuals preserve the fixed-Sobolev mixed-word radius. -/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerMeanCoefficients EulerParameterWordGevrey EulerGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {K E ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  (N : C(K,Space →ᵇ E →L[ℝ] ℝ)) (M : C(K,Space →ᵇ E →L[ℝ] E))
  (f v : C(K,CylinderL2 period E))

/-- The actual scalar coefficient of the normal residual, as a cylinder L² path. -/
def normalResidualPath : C(K,CylinderL2 period ℝ) :=
  fullMultiplierMap period N (f - (2 : ℝ) • fullMultiplierMap period M v)

theorem normalResidualPath_contDiff
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N))
    (hM : ContDiff ℝ ∞ (translateCoefficientPath M))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate period a f))
    (hv : ContDiff ℝ ∞ (fun a => pathTranslate period a v)) :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (normalResidualPath period N M f v)) := by
  apply product_orbit_contDiff period N hN
  simpa [map_sub,map_smul] using
    hf.sub ((product_orbit_contDiff period M hM v hv).const_smul (2 : ℝ))

/-- Both multiplications and the subtraction preserve exactly the input external radius. -/
theorem normalResidualPath_block_bound
    (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) q
    (hN : ContDiff ℝ ∞ (translateCoefficientPath N))
    (hM : ContDiff ℝ ∞ (translateCoefficientPath M))
    (hf : ContDiff ℝ ∞ (fun a => pathTranslate period a f))
    (hv : ContDiff ℝ ∞ (fun a => pathTranslate period a v))
    Rc CN CM R Df Dv (hRc : 0 ≤ Rc) (hCN : 0 ≤ CN) (hCM : 0 ≤ CM)
    (hDf : 0 ≤ Df) (hDv : 0 ≤ Dv) (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N) a‖ ≤ CN*majorant Rc 0 n)
    (hbM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath M) a‖ ≤ CM*majorant Rc 0 n)
    d
    (hbf : ∀ n, block directions q (fun a => pathTranslate period a f) n 0 ≤ Df*majorant R d n)
    (hbv : ∀ n, block directions q (fun a => pathTranslate period a v) n 0 ≤ Dv*majorant R d n)
    n :
    block directions q (fun a => pathTranslate period a (normalResidualPath period N M f v)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc CN*(Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv))*
        majorant R d n := by
  let w := fullMultiplierMap period M v
  have hw : ContDiff ℝ ∞ (fun a => pathTranslate period a w) := by apply (product_orbit_contDiff period M hM v hv)
  exact product_orbit_block_bound period N hN directions hd q (f - (2 : ℝ) • w) (show ContDiff ℝ ∞ (fun a => pathTranslate period a (f - (2 : ℝ) • w)) by simpa [map_sub,map_smul] using hf.sub (hw.const_smul (2 : ℝ)))
    Rc CN R (Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv) hRc hCN
    (add_nonneg hDf (mul_nonneg (mul_nonneg (by norm_num)
      (sobolevCoefficientAmplitude_nonneg q Rc CM hRc hCM)) hDv)) hR hbN d (fun j ↦ show block directions q (fun a => pathTranslate period a (f - (2 : ℝ) • w)) j 0 ≤
      (Df+6*sobolevCoefficientAmplitude ι q Rc CM*Dv)*majorant R d j by
          rw [(show (fun a => pathTranslate period a (f - (2 : ℝ) • w)) =
              (fun a => pathTranslate period a f - (2 : ℝ) • pathTranslate period a w) by
              funext a
              simp [map_sub,map_smul])]
          have hs := block_smul_le directions q (2 : ℝ) (fun a => pathTranslate period a w) hw j 0
          norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
          exact (block_sub_le directions q (fun a => pathTranslate period a f)
            (fun a => (2 : ℝ) • pathTranslate period a w) hf (hw.const_smul 2) j 0).trans
            ((add_le_add (hbf j) (hs.trans (mul_le_mul_of_nonneg_left ((fun j ↦ (product_orbit_block_bound period M hM directions hd q v hv Rc CM R Dv hRc hCM hDv hR hbM d hbv j : block directions q (fun a => pathTranslate period a w) j 0 ≤
          (3*sobolevCoefficientAmplitude ι q Rc CM*Dv)*majorant R d j)) j) (by norm_num)))).trans_eq (by ring))) n

end EulerLpCylinderRectangular
