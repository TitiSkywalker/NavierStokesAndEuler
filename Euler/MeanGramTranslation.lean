module

public import Euler.TimeLpGramInverse
public import Euler.MeanFixedTranslation
public import Euler.MeanStrongCoordinates
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Translation covariance of the actual mean acceleration

The Gram inverse on the fixed solenoidal time space is the genuine coercive
inverse. Its translated family has the same lower bound, and its application
is the spatial orbit of the original acceleration. The final identification
uses the already proved strong equation of the actual variational solution.
-/

noncomputable section

open EulerMeanSolenoidal EulerTimeLp

-- Reuse the nested Hilbert-space instances throughout both namespaces.
local instance : NormedAddCommGroup solenoidalSpace := inferInstance
local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

namespace EulerMeanGramTranslation

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerMeanSolenoidal EulerMeanTimeTranslation EulerMeanOperatorTranslation
  EulerMeanFixedTranslation EulerMeanVariationalInverse EulerTimeLp
  EulerVolterraConvolution EulerTimeLpGramInverse EulerCoerciveProjection
  EulerTransverseGramInverse EulerTransverseStrongEstimates

variable (T : ℝ) (hT : 0 ≤ T)

/-- The actual spatially translated frame retains its original lower bound. -/
theorem translatedFrame_lower F c
    (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    a t v :
    c*‖v‖^2 ≤ ‖solenoidalFrame T (translatePath T a F) t v‖^2 := by
  have h := hF t (solenoidalTranslation (-a) v)
  change c*‖solenoidalTranslation (-a) v‖^2 ≤
    ‖F t (translation (-a) (v : L2))‖^2 at h
  change c*‖v‖^2 ≤ ‖translation a (F t (translation (-a) (v : L2)))‖^2
  simpa [LinearIsometry.norm_map] using h

/-- The adjoint frame multiplier transforms by ordinary spatial translation. -/
theorem frameMultiplier_adjoint_translate a
    F f :
    (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
        (timeTranslation T a f) =
      timeSolenoidalTranslation T a ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) := by
  apply eq_of_translated_pairing T a
  intro v
  exact (adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T (translatePath T a F)))
      (timeSolenoidalTranslation T a v) (timeTranslation T a f)).trans
    ((congrArg (fun z => ⟪timeTranslation T a f,z⟫_ℝ)
        (frameMultiplier_translate T hT a F v)).trans
      (((timeTranslation T a).inner_map_map f (timeMultiplier T hT (solenoidalFrame T F) v)).trans
        ((adjoint_inner_left (timeMultiplier T hT (solenoidalFrame T F)) v f).symm.trans
          ((timeSolenoidalTranslation T a).inner_map_map
            ((timeMultiplier T hT (solenoidalFrame T F)).adjoint f) v).symm)))

/-- The genuine fixed-coordinate acceleration recovered from velocity and forcing. -/
def meanAcceleration (F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (c : ℝ) (hc : 0 < c) (hF : ∀ t v, c*‖v‖^2 ≤ ‖solenoidalFrame T F t v‖^2)
    (v : TimeLp T solenoidalSpace) (f : TimeLp T L2) : TimeLp T solenoidalSpace :=
  gramSolver T hT (solenoidalFrame T F) c hc hF
    ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
      (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))

/-- The translated acceleration is obtained by the actual translated coefficients. -/
theorem meanAcceleration_translate a
    F F₁
    c hc hF
    (v : TimeLp T solenoidalSpace) f :
    meanAcceleration T hT (translatePath T a F) (translatePath T a F₁) c hc
        (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a v) (timeTranslation T a f) =
      timeSolenoidalTranslation T a (meanAcceleration T hT F F₁ c hc hF v f) := by
  exact (congrArg (gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
      (translatedFrame_lower T F c hF a)) ((congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
            ((congrArg (fun z => timeTranslation T a f-(2 : ℝ) • z)
                (frameMultiplier_translate T hT a F₁ v)).trans (by simp [map_sub, map_smul]) : timeTranslation T a f-(2 : ℝ) •
            timeMultiplier T hT (solenoidalFrame T (translatePath T a F₁))
              (timeSolenoidalTranslation T a v) =
            timeTranslation T a (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v))).trans
          (frameMultiplier_adjoint_translate T hT a F
            (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v)))).trans
    ((fun a
      F c hc
      hF
      g ↦ show gramSolver T hT (solenoidalFrame T (translatePath T a F)) c hc
          (translatedFrame_lower T F c hF a) (timeSolenoidalTranslation T a g) =
        timeSolenoidalTranslation T a (gramSolver T hT (solenoidalFrame T F) c hc hF g) by
        apply (coerciveEquiv (gramOperator T hT (solenoidalFrame T (translatePath T a F))) c hc
          (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
            (translatedFrame_lower T F c hF a))).injective
        simp [coerciveEquiv_apply]
        exact (operator_inverse_apply (gramOperator T hT (solenoidalFrame T (translatePath T a F)))
            c hc (gramOperator_coercive T hT (solenoidalFrame T (translatePath T a F)) c
              (translatedFrame_lower T F c hF a)) (timeSolenoidalTranslation T a g)).trans (((fun u ↦ ((congrArg (timeMultiplier T hT (solenoidalFrame T (translatePath T a F))).adjoint
               (frameMultiplier_translate T hT a F u)).trans
                 (frameMultiplier_adjoint_translate T hT a F (timeMultiplier T hT (solenoidalFrame T F) u)) : gramOperator T hT (solenoidalFrame T (translatePath T a F))
            (timeSolenoidalTranslation T a u) =
            timeSolenoidalTranslation T a (gramOperator T hT (solenoidalFrame T F) u))) (gramSolver T hT (solenoidalFrame T F) c hc hF g)).trans
             (congrArg (timeSolenoidalTranslation T a)
               (operator_inverse_apply (gramOperator T hT (solenoidalFrame T F)) c hc
                 (gramOperator_coercive T hT (solenoidalFrame T F) c hF) g))).symm) a F c hc hF
      ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
        (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) v)))

end EulerMeanGramTranslation

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerVolterraConvolution
  EulerMeanSolenoidal EulerTransverseGramInverse EulerTransverseStrongEstimates
  EulerTimeLpGramInverse EulerMeanGramTranslation

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The acceleration already constructed from the strong weak-solution theorem
is exactly the coercive Gram solve used for the spatial estimates. -/
theorem acceleration_eq_meanAcceleration c hc
    hF :
    s.acceleration = meanAcceleration T hT F F₁ c hc hF s.velocityLp f := (EulerTransverseStrongEstimates.acceleration_eq_inverse T (solenoidalFrame T F)
    (solenoidalFrame T F₁) c hc hF hT s.velocityLp s.acceleration f (show ∀ᵐ t ∂timeMeasure T,
      gram (extendPath T hT (solenoidalFrame T F) t) (s.acceleration t) =
      (solenoidalFrame T F (projIcc 0 T hT t)).adjoint
        (f t-(2 : ℝ) • solenoidalFrame T F₁ (projIcc 0 T hT t) (s.velocityLp t)) by
        filter_upwards [s.equation, s.velocity_ae] with t ht hv
        exact gram_equation_of_ordinary (F (projIcc 0 T hT t)) (F₁ (projIcc 0 T hT t))
          (f t) (s.acceleration t) (s.velocityLp t) (ht.trans (congrArg (fun v : solenoidalSpace =>
              solenoidalProjection ((F (projIcc 0 T hT t)).adjoint
                (f t-(2 : ℝ) • F₁ (projIcc 0 T hT t) (v : L2)))) hv).symm))).trans
      (congrArg (fun G : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace =>
        G ((timeMultiplier T hT (solenoidalFrame T F)).adjoint
          (f-(2 : ℝ) • timeMultiplier T hT (solenoidalFrame T F₁) s.velocityLp)))
        (gramSolver_eq_multiplier T hT (solenoidalFrame T F) c hc hF)).symm

end EulerMeanVariationalInverse.StrongMeanEvolution
