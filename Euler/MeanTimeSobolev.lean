module

public import Euler.TimeH1SobolevReconstruction
public import Euler.MeanContinuousPhysical
public import Euler.MeanContinuousSobolev
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Genuine mean time traces and physical fields in fixed Sobolev word blocks

The fixed time reconstruction and actual frame products preserve the input
radius. No conversion of forcing or solution tensors is used.
-/

noncomputable section

namespace EulerMeanTimeSobolev

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanOperatorTranslation EulerMeanVariationalInverse
  EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath EulerMeanContinuousPhysical
  EulerMeanFixedCoefficientRegularity EulerMeanFixedCoefficientGevrey
  EulerContinuousTimeIntegral EulerContinuousPathCalculus EulerGevrey
  EulerParameterWordGevrey
open scoped ContDiff

local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,L2 →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance
local instance (T : ℝ) : NormedSpace ℝ C(Icc (0 : ℝ) T,solenoidalSpace →L[ℝ] L2) := inferInstance

/-- Multiplication by the genuine mean frame preserves the fixed base order
and the external radius. Its coefficient cost is paid once. -/
theorem framePathApply_translation_block_gevrey {ι} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) q
    T F
    v
    (hF : ContDiff ℝ ∞ (fun a => translatePath T a F))
    (hv : ContDiff ℝ ∞ (fun a => coordinatePathTranslation T a v))
    Rc R CF Cv (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCv : 0 ≤ Cv) d
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q (fun b => coordinatePathTranslation T b v) n a ≤ Cv*majorant R d n)
    n a :
    block directions q (fun b => pathTranslation T b (multiplier (solenoidalFrame T F) v)) n a ≤
      (3*sobolevCoefficientAmplitude ι q Rc CF*Cv)*majorant R d n := by
  let Q := fun b => solenoidalFrame T (translatePath T b F)
  let A := fun b => multiplier (Q b)
  have hQ : ContDiff ℝ ∞ Q := contDiff_solenoidalFrame T (translatePath T · F) hF
  have hA : ContDiff ℝ ∞ A := by apply (contDiff_multiplier Q hQ)
  exact (congrArg (fun g => block directions q g n a)
    (framePathApply_orbit_eq T F v)).trans_le (block_clm_apply_gevrey directions q A (coordinatePathTranslation T · v)
        hA hv (sobolevCoefficientRadius ι Rc) R (sobolevCoefficientAmplitude ι q Rc CF) Cv
        (sobolevCoefficientRadius_nonneg Rc hRc) hRcR
        (sobolevCoefficientAmplitude_nonneg q Rc CF hRc hCF) hCv (coefficientBlock_of_tensor_bound directions hd q A hA Rc CF hRc hCF (multiplier_bound Q hQ Rc CF hRc hCF 0
            (solenoidalFrame_bound T (translatePath T · F) hF Rc CF hRc hCF 0 hFb))) d hvb n a)

end EulerMeanTimeSobolev

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation EulerMeanCoordinatePath
  EulerMeanContinuousPhysical EulerMeanContinuousAcceleration EulerMeanTimeSobolev
  EulerContinuousTimeIntegral EulerTimeH1SobolevReconstruction EulerTimeLp EulerVolterraConvolution
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The actual H¹ coordinate trace preserves all external/base spatial words. -/
theorem coordinateVelocityPath_translation_block_gevrey {ι} [Fintype ι]
    (directions : ι → Space) q (hTpos : 0 < T)
    (hv : ContDiff ℝ ∞ (fun a => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ ∞ (fun a => timeSolenoidalTranslation T a s.acceleration))
    R Cv Ca d
    (hvb : ∀ n a, block directions q (fun b => timeSolenoidalTranslation T b s.velocityLp) n a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b => timeSolenoidalTranslation T b s.acceleration) n a ≤ Ca*majorant R d n)
    n a :
    block directions q (fun b => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      (T⁻¹*Real.sqrt T*Cv+2*Real.sqrt T*Ca)*majorant R d n := by simp_all [s.coordinateVelocityPath_orbit_eq, reconstruction_block_gevrey]

/-- The continuous physical velocity is the literal frame product at every time. -/
theorem continuousVelocity_eq_frame (hTpos : 0 < T)
    (hF : ∀ t,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t) :
    s.continuousVelocity = multiplier (solenoidalFrame T F) s.coordinateVelocityPath := by
  apply ContinuousMap.ext
  intro t
  exact (s.continuousVelocity_eq_physicalPath hTpos hF t).trans
    (congrArg (fun r => F r (s.velocity t : L2))
      (projIcc_of_mem hT t.property))

/-- The actual physical time derivative is bounded by its two real frame
products, in exactly the same fixed Sobolev blocks. -/
theorem classicalPhysicalDerivative_translation_block_gevrey {ι} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) q
    c hc (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    fC
    (hF : ContDiff ℝ ∞ (fun a => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a => coordinatePathTranslation T a s.coordinateVelocityPath))
    (ha : ContDiff ℝ ∞ (fun a => coordinatePathTranslation T a (s.classicalAcceleration c hc hLower fC)))
    Rc R CF CF₁ Cv Ca (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCv : 0 ≤ Cv) (hCa : 0 ≤ Ca) d
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hvb : ∀ n a, block directions q (fun b => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤ Cv*majorant R d n)
    (hab : ∀ n a, block directions q (fun b => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a ≤ Ca*majorant R d n)
    n a :
    block directions q (fun b => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) n a ≤
      (3*(sobolevCoefficientAmplitude ι q Rc CF₁*Cv+
        sobolevCoefficientAmplitude ι q Rc CF*Ca))*majorant R d n := by
  rw [(show (fun b => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) =
      (fun b => pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath)) +
      (fun b => pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC))) by
      funext b
      exact (congrArg (pathTranslation T b) (s.classicalPhysicalDerivative_eq_products c hc hLower fC)).trans
        ((pathTranslation T b).map_add _ _))]
  exact (block_add_gevrey directions q
      (fun b => pathTranslation T b (multiplier (solenoidalFrame T F₁) s.coordinateVelocityPath))
      (fun b => pathTranslation T b (multiplier (solenoidalFrame T F) (s.classicalAcceleration c hc hLower fC)))
      (framePathApply_translation_contDiff T F₁ s.coordinateVelocityPath hF₁ hv)
      (framePathApply_translation_contDiff T F (s.classicalAcceleration c hc hLower fC) hF ha)
      R (3*sobolevCoefficientAmplitude ι q Rc CF₁*Cv) (3*sobolevCoefficientAmplitude ι q Rc CF*Ca) d
      (framePathApply_translation_block_gevrey directions hd q T F₁ s.coordinateVelocityPath
        hF₁ hv Rc R CF₁ Cv hRc hRcR hCF₁ hCv d hF₁b hvb)
      (framePathApply_translation_block_gevrey directions hd q T F (s.classicalAcceleration c hc hLower fC)
        hF ha Rc R CF Ca hRc hRcR hCF hCa d hFb hab) n a).trans_eq (by ring)

end EulerMeanVariationalInverse.StrongMeanEvolution
