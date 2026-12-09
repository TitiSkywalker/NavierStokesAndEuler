module

public import Euler.TimeLpAccelerationSobolev
public import Euler.MeanAccelerationGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The genuine mean acceleration estimate in fixed-Hq external word blocks. -/

noncomputable section

namespace EulerMeanAccelerationSobolev

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanVariationalInverse EulerMeanGramTranslation EulerMeanAccelerationGevrey
  EulerTimeLp EulerVolterraConvolution EulerMeanFixedCoefficientRegularity
  EulerMeanFixedCoefficientGevrey EulerTimeLpGramSobolev EulerTimeLpAccelerationSobolev
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance : NormedAddCommGroup (L2 →L[ℝ] L2) := inferInstance
local instance : NormedSpace ℝ (L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T, solenoidalSpace →L[ℝ] L2) := inferInstance


variable {ι : Type*} [Fintype ι]

/-- The actual acceleration of the constructed mean field spends one shift
relative to its input blocks, at the same fixed Sobolev order and radius. -/
theorem meanAcceleration_translation_block_gevrey
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) q
    T hT F F₁
    c hc (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (v : TimeLp T solenoidalSpace) f
    (hF : ContDiff ℝ ∞ (fun a => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a => timeSolenoidalTranslation T a v))
    (hf : ContDiff ℝ ∞ (fun a => timeTranslation T a f))
    Rc R CF CF₁ Cf Cv (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hstrong : 2*gramBlockCost ι q c Rc CF (accelerationBlockAmplitude ι q Rc CF CF₁ Cf Cv)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    d
    (hfb : ∀ n a, block directions q (fun b => timeTranslation T b f) n a ≤ Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b => timeSolenoidalTranslation T b v) n a ≤ Cv*majorant R d n)
    n a :
    block directions q (fun b =>
      timeSolenoidalTranslation T b (meanAcceleration T hT F F₁ c hc hLower v f)) n a ≤
        majorant R (d+1) n := by
  let Q := fun b => solenoidalFrame T (translatePath T b F)
  let Q₁ := fun b => solenoidalFrame T (translatePath T b F₁)
  exact (congrArg (fun g => block directions q g n a)
    (meanAcceleration_orbit_eq T hT F F₁ c hc hLower v f)).trans_le (solution_block_bound directions hd q T hT Q Q₁ c hc
        (translatedFrame_lower T F c hLower) (timeTranslation T · f)
        (timeSolenoidalTranslation T · v) (contDiff_solenoidalFrame T (translatePath T · F) hF : ContDiff ℝ ∞ Q) (contDiff_solenoidalFrame T (translatePath T · F₁) hF₁ : ContDiff ℝ ∞ Q₁) hf hv
        Rc R CF CF₁ Cf Cv hRc hRcR hCF hCF₁ hCf hCv hstrong (solenoidalFrame_bound T (translatePath T · F) hF Rc CF hRc hCF 0 hFb : ∀ k b, ‖iteratedFDeriv ℝ k Q b‖ ≤ CF*majorant Rc 0 k) (solenoidalFrame_bound T (translatePath T · F₁) hF₁ Rc CF₁ hRc hCF₁ 0 hF₁b : ∀ k b, ‖iteratedFDeriv ℝ k Q₁ b‖ ≤ CF₁*majorant Rc 0 k) d hfb hvb n a)

end EulerMeanAccelerationSobolev
