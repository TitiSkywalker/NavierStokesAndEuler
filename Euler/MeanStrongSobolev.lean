module

public import Euler.MeanAccelerationSobolev
public import Euler.MeanClassicalSpatialTime
public import Euler.MeanStrongContinuousGevrey
public import Euler.MeanTimeSobolev
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Fixed-Hq bounds for the actual classical mean field and its time derivative

Starting with the proved weak inverse's one-shift coordinate bound, this
result gives the actual continuous physical field at shift d+2 and its true
within-time derivative at shift d+3. All use the identical external radius.
-/

noncomputable section

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanTimeContinuousTranslation
  EulerMeanCoordinatePath EulerMeanContinuousAcceleration EulerMeanContinuousSobolev
  EulerMeanTimeSobolev EulerMeanAccelerationSobolev EulerMeanGramTranslation
  EulerMeanStrongGevrey EulerMeanStrongContinuousGevrey EulerTimeLp EulerVolterraConvolution
  EulerTimeLpGramSobolev EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T,L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The true field and time derivative have same-radius fixed-Sobolev bounds.
The time derivative is proved on [0,T], including within-set endpoints. -/
theorem strong_time_block_bounds {ι} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) q
    (hTpos : 0 < T) c hc
    (hLower : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    fC
    (hRep : (f : ℝ → L2) =ᵐ[timeMeasure T] extendPath T hT fC)
    (hFTime : ∀ t,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF : ContDiff ℝ ∞ (fun a => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a => translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a => timeSolenoidalTranslation T a s.velocityLp))
    (hf : ContDiff ℝ ∞ (fun a => timeTranslation T a f))
    (hfC : ContDiff ℝ ∞ (fun a => pathTranslation T a fC))
    Rc R CF CF₁ Cf (hRc : 0 ≤ Rc) (hR : 1 ≤ R)
    (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf)
    (hstrong : 2*gramBlockCost ι q c Rc CF (accelerationBlockAmplitude ι q Rc CF CF₁ Cf 1)*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hstrongC : 2*gramBlockCost ι q c Rc CF
      (accelerationBlockAmplitude ι q Rc CF CF₁ Cf (coordinateTraceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    d
    (hfb : ∀ n a, block directions q (fun b => timeTranslation T b f) n a ≤ Cf*majorant R d n)
    (hfCb : ∀ n a, block directions q (fun b => pathTranslation T b fC) n a ≤ Cf*majorant R d n)
    (hvb : ∀ n a, block directions q (fun b => timeSolenoidalTranslation T b s.velocityLp) n a ≤ majorant R (d+1) n) :
    (∀ n a, block directions q (fun b => pathTranslation T b s.continuousVelocity) n a ≤
      (3*sobolevCoefficientAmplitude ι q Rc CF*coordinateTraceCost T)*majorant R (d+2) n) ∧
    (∀ n a, block directions q
      (fun b => pathTranslation T b (s.classicalPhysicalDerivative c hc hLower fC)) n a ≤
      (3*(sobolevCoefficientAmplitude ι q Rc CF₁*coordinateTraceCost T+
        sobolevCoefficientAmplitude ι q Rc CF))*majorant R (d+3) n) ∧
    (∀ t, HasDerivWithinAt (extendPath T hT s.continuousVelocity)
      (s.classicalPhysicalDerivative c hc hLower fC t) (Icc (0 : ℝ) T) t) := by
  have hA : 0 ≤ coordinateTraceCost T := coordinateTraceCost_nonneg T hT
  have ha := s.acceleration_orbit_contDiff c hc hLower hF hF₁ hv hf
  have hvc := s.coordinateVelocityPath_translation_contDiff hTpos hv ha
  have hB (n a) : block directions q (fun b => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
      coordinateTraceCost T*majorant R (d+2) n := by
    simpa [mul_one, coordinateTraceCost] using
      s.coordinateVelocityPath_translation_block_gevrey directions q hTpos hv ha R 1 1 (d+2) (fun (n a) ↦ show block directions q (fun b => timeSolenoidalTranslation T b s.velocityLp) n a ≤
      1*majorant R (d+2) n by simpa [one_mul] using (hvb n a).trans (majorant_shift_mono R hR (d+1) n)) (fun (n a) ↦ show block directions q (fun b => timeSolenoidalTranslation T b s.acceleration) n a ≤
      1*majorant R (d+2) n by
          simpa [one_mul] using (fun (n a) ↦ show block directions q (fun b => timeSolenoidalTranslation T b s.acceleration) n a ≤
          majorant R (d+2) n by
              refine (congrArg (fun v =>
                block directions q (fun b => timeSolenoidalTranslation T b v) n a)
                (s.acceleration_eq_meanAcceleration c hc hLower)).trans_le ?_
              simpa using meanAcceleration_translation_block_gevrey directions hd q
                T hT F F₁ c hc hLower s.velocityLp f hF hF₁ hv hf Rc R CF CF₁ Cf 1
                hRc hRcR hCF hCF₁ hCf zero_le_one hstrong hFb hF₁b (d+1) (fun (n a) ↦ ((hfb n a).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR d n) hCf) : block directions q (fun b => timeTranslation T b f) n a ≤
              Cf*majorant R (d+1) n)) (fun (n a) ↦ show block directions q (fun b => timeSolenoidalTranslation T b s.velocityLp) n a ≤
              1*majorant R (d+1) n by simpa [one_mul] using hvb n a) n a) n a) n a
  refine ⟨?_, ?_, s.continuousVelocity_hasDerivWithinAt c hc hLower fC hTpos hRep hFTime⟩ <;> intro n a
  · simp only [s.continuousVelocity_eq_frame hTpos hFTime]
    exact framePathApply_translation_block_gevrey directions hd q T F s.coordinateVelocityPath
      hF hvc Rc R CF (coordinateTraceCost T) hRc hRcR hCF hA (d+2) hFb hB n a
  · simpa [mul_one] using s.classicalPhysicalDerivative_translation_block_gevrey
          directions hd q c hc hLower fC hF hF₁ hvc (s.classicalAcceleration_translation_contDiff c hc hLower fC hF hF₁ hvc hfC) Rc R CF CF₁ (coordinateTraceCost T) 1
          hRc hRcR hCF hCF₁ hA zero_le_one (d+3) hFb hF₁b (fun (n a) ↦ ((hB n a).trans (mul_le_mul_of_nonneg_left (majorant_shift_mono R hR (d+2) n) hA) : block directions q (fun b => coordinatePathTranslation T b s.coordinateVelocityPath) n a ≤
          coordinateTraceCost T*majorant R (d+3) n)) (fun (n a) ↦ show block directions q
          (fun b => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a ≤
            1*majorant R (d+3) n by
              simpa [one_mul] using (fun (n a) ↦ show block directions q
              (fun b => coordinatePathTranslation T b (s.classicalAcceleration c hc hLower fC)) n a ≤
                majorant R (d+3) n by
                    simpa [meanAccelerationPath, classicalAcceleration] using meanAccelerationPath_translation_block_gevrey
                      T F F₁ c hc hLower s.coordinateVelocityPath fC directions hd q hF hF₁ hvc hfC
                      Rc R CF CF₁ Cf (coordinateTraceCost T) hRc hRcR hCF hCF₁ hCf hA
                      hstrongC hFb hF₁b (d+2) (fun (n a) ↦ (((hfCb n a).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR d (d+2) n (by omega)) hCf)) : block directions q (fun b => pathTranslation T b fC) n a ≤
                    Cf*majorant R (d+2) n)) hB n a) n a) n a

end EulerMeanVariationalInverse.StrongMeanEvolution
