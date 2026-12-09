module

public import Euler.ParameterSobolevCoefficient
public import Euler.ParameterSobolevGevrey
public import Euler.ParameterSobolevProductGevrey
public import Euler.MeanTranslatedGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Genuine fixed-Hq bounds for the constructed mean inverse

The input and output use the same ordered spatial words, the same fixed base
Sobolev order, and the same radius. Only the known coefficient estimates are
converted from tensor bounds. Their finite Sobolev cost is paid once, before
applying the actual inverse recurrence.
-/

noncomputable section

namespace EulerMeanFixedSobolevGevrey

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerTimeLp
  EulerMeanTimeTranslation EulerMeanOperatorTranslation EulerMeanFixedSpaceInverse
  EulerMeanFixedTranslation EulerMeanTranslatedInverse EulerMeanFixedCoefficientRegularity
  EulerMeanFixedCoefficientGevrey EulerMeanTranslatedGevrey EulerCoerciveProjection
  EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse
  EulerParameterWordGevrey EulerTerminalTimePrimitive EulerTimeLpCoefficientGevrey
open scoped ContDiff

-- Reuse the nested Hilbert-space instances in the adjoint and inverse estimates.
local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- Coefficient-only amplitude of the full mean form in a fixed base order. -/
def operatorBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ CH CM CA L : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q Rc (operatorAmplitude T CF CF₁ CH CM CA L)

/-- Pulling back the right side is a multiplication in the same Sobolev block. -/
def forcingBlockAmplitude (ι : Type*) [Fintype ι] (q : ℕ)
    (T Rc CF CF₁ Cf : ℝ) : ℝ :=
  3*sobolevCoefficientAmplitude ι q Rc (T*(T*CF₁+CF))*Cf

/-- Actual derivatives of the force-pullback operator, before applying it to
any forcing. No forcing derivative is converted to a tensor norm. -/
theorem forcingOperator_bound {P} [NormedAddCommGroup P] [NormedSpace ℝ P]
    T hT
    F F₁
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    Rc CF CF₁ (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ CF₁*majorant Rc 0 n)
    n (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => -(fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint) x‖ ≤
      (T*(T*CF₁+CF))*majorant Rc 0 n := by
  have hD0 : 0 ≤ T*CF₁+CF := by positivity
  exact neg_bound (fun y => (fixedMeanPrimitive T hT (F y) (F₁ y)).adjoint)
    Rc (T*(T*CF₁+CF)) 0
    (adjoint_bound (fun y => fixedMeanPrimitive T hT (F y) (F₁ y)) (contDiff_fixedMeanPrimitive T hT F F₁ hF hF₁)
      Rc (T*(T*CF₁+CF)) hRc (by positivity) 0 (fun k y ↦ show ‖iteratedFDeriv ℝ k (fun z => fixedMeanPrimitive T hT (F z) (F₁ z)) y‖ ≤
        (T*(T*CF₁+CF))*majorant Rc 0 k by
          exact (clm_comp_const_left_bound (primitiveTimeLp (E := L2) T hT)
              (fun z => fixedMeanDerivative T hT (F z) (F₁ z)) (contDiff_fixedMeanDerivative T hT F F₁ hF hF₁) Rc (T*CF₁+CF) hRc hD0 0
              (fixedMeanDerivative_bound T hT F F₁ hF hF₁ Rc CF CF₁ hRc hCF hCF₁ 0 hFb hF₁b) k y).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (primitive_norm_le_time (E := L2) T hT) hD0)
            (majorant_nonneg Rc hRc 0 k)))) n x

variable {ι : Type*} [Fintype ι]
  (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L c : ℝ)
  (hc : 0 < c)
  (hcoercive : ∀ v, c*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v,v⟫_ℝ)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
include hd in
/-- A genuine one-shift fixed-Hq estimate for the spatial orbit of the actual
mean solution, at the identical forcing radius and with grade-independent
constants. The fixed-Hq cost is computed from the original L² inverse. -/
theorem solution_translation_block_gevrey
    (hF : ContDiff ℝ ∞ (fun a => translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a => translatePath T a F₁))
    (hH : ContDiff ℝ ∞ (fun a => translatePath T a H))
    (hM0 : ContDiff ℝ ∞ (fun a => translateOperator a M0))
    (hA : ContDiff ℝ ∞ (fun a => translateOperator a A))
    f (hf : ContDiff ℝ ∞ (fun a => timeTranslation T a f))
    Rc R M CF CF₁ CH CM CA Cf
    (hRc : 0 ≤ Rc) (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCH : 0 ≤ CH)
    (hCM : 0 ≤ CM) (hCA : 0 ≤ CA) (hCf : 0 ≤ Cf)
    (hM : 1 ≤ M)
    (hMC : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L) q*
      operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L ≤ M)
    (hMD : sobolevInverseCost c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L) q*
      forcingBlockAmplitude ι q T Rc CF CF₁ Cf ≤ M)
    (hR : 2*M*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F) a‖ ≤ CF*majorant Rc 0 n)
    (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b F₁) a‖ ≤ CF₁*majorant Rc 0 n)
    (hHb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translatePath T b H) a‖ ≤ CH*majorant Rc 0 n)
    (hMb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translateOperator b M0) a‖ ≤ CM*majorant Rc 0 n)
    (hAb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b => translateOperator b A) a‖ ≤ CA*majorant Rc 0 n)
    d (hfb : ∀ n a, block directions q (fun b => timeTranslation T b f) n a ≤ Cf*majorant R d n)
    n x :
    block directions q (fun a => timeSolenoidalTranslation T a
      (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
        (-(fixedMeanPrimitive T hT F F₁).adjoint f))) n x ≤ majorant R (d+1) n := by
  let O := fun a => translatedMeanOperator T hT a F F₁ H M0 A L
  let J := fun a => -(translatedMeanPrimitive T hT a F F₁).adjoint
  let u := fun a => timeSolenoidalTranslation T a
    (coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) c hc hcoercive
      (-(fixedMeanPrimitive T hT F F₁).adjoint f))
  let g := fun a => J a (timeTranslation T a f)
  have hO : ContDiff ℝ ∞ O :=
    contDiff_fixedMeanOperator T hT (translatePath T · F) (translatePath T · F₁)
      (translatePath T · H) (translateOperator · M0) (translateOperator · A)
      L hF hF₁ hH hM0 hA
  have hJ0 : ContDiff ℝ ∞ (fun a => translatedMeanPrimitive T hT a F F₁) :=
    contDiff_fixedMeanPrimitive T hT (translatePath T · F) (translatePath T · F₁) hF hF₁
  have hJ : ContDiff ℝ ∞ J :=
    ((realAdjoint (U := TimeLp T solenoidalSpace) (E := TimeLp T L2)).contDiff.comp hJ0).neg
  have hOb (k a) : ‖iteratedFDeriv ℝ k O a‖ ≤ operatorAmplitude T CF CF₁ CH CM CA L*majorant Rc 0 k :=
    fixedMeanOperator_bound T hT (translatePath T · F)
      (translatePath T · F₁) (translatePath T · H)
      (translateOperator · M0) (translateOperator · A) L hF hF₁ hH hM0 hA
      Rc CF CF₁ CH CM CA hRc hCF hCF₁ hCH hCM hCA hFb hF₁b hHb hMb hAb k a
  have hO0 := operatorAmplitude_nonneg T CF CF₁ CH CM CA L hT hCH hCM hCA
  have hB : 0 ≤ sobolevCoefficientAmplitude ι q Rc (T*(T*CF₁+CF)) :=
    sobolevCoefficientAmplitude_nonneg q Rc _ hRc (by positivity)
  have hr₀ : 0 ≤ sobolevCoefficientRadius ι Rc := sobolevCoefficientRadius_nonneg Rc hRc
  apply block_inverse_gevrey directions q O u g hO (solution_translation_contDiff T hT F F₁ H M0 A L c hc hcoercive f hO hJ0 hf : ContDiff ℝ ∞ u) (hJ.clm_apply hf : ContDiff ℝ ∞ g) (fun a ↦ show O a (u a) = g a by
      dsimp [u]
      exact (congrArg (O a)
        (translatedMeanSolver_covariance T hT F F₁ H M0 A L c hc hcoercive a f).symm).trans
          (operator_inverse_apply (O a) c hc
            (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) _))
    (translatedMeanInverse T hT F F₁ H M0 A L c hc hcoercive)
    (fun a v => inverse_operator_apply (O a) c hc
      (translatedMeanOperator_coercive T hT a F F₁ H M0 A L c hcoercive) v)
    c⁻¹ (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L)
    (operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L)
    (forcingBlockAmplitude ι q T Rc CF CF₁ Cf) M (sobolevCoefficientRadius ι Rc) R
    (sobolevCoefficientAmplitude_nonneg q Rc _ hRc hO0 : 0 ≤ operatorBlockAmplitude ι q T Rc CF CF₁ CH CM CA L) (show 0 ≤ forcingBlockAmplitude ι q T Rc CF CF₁ Cf by
        unfold forcingBlockAmplitude
        positivity) hM hMC hMD hr₀ hR
    (translatedMeanInverse_norm T hT F F₁ H M0 A L c hc hcoercive)
    (baseSize_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb) _ d (fun (k a) ↦ ((block_clm_apply_gevrey directions q J (timeTranslation T · f) hJ hf
        (sobolevCoefficientRadius ι Rc) R _ Cf hr₀ (show sobolevCoefficientRadius ι Rc ≤ R by nlinarith) hB hCf (fun (k a) ↦ (coefficientBlock_of_tensor_bound directions hd q J hJ Rc _ hRc
            (show 0 ≤ T*(T*CF₁+CF) by positivity) (fun (k a) ↦ ((forcingOperator_bound T hT (translatePath T · F) (translatePath T · F₁)
                hF hF₁ Rc CF CF₁ hRc hCF hCF₁ hFb hF₁b k a) : ‖iteratedFDeriv ℝ k J a‖ ≤ (T*(T*CF₁+CF))*majorant Rc 0 k)) k a)) d hfb k a) : block directions q g k a ≤ forcingBlockAmplitude ι q T Rc CF CF₁ Cf*majorant R d k)) n x
  intro j a
  simpa [majorant, Nat.add_zero, operatorBlockAmplitude] using (fun (k a) ↦ coefficientBlock_of_tensor_bound directions hd q O hO Rc _ hRc hO0 hOb k a) (j+1) a

end EulerMeanFixedSobolevGevrey
