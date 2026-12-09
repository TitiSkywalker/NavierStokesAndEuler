module

public import Euler.OrdinaryGradientEnergy
public import Euler.OrdinaryEulerHigherEnergy
public import Euler.OrdinaryVariableGronwall
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-! Actual gradient-supremum control of Euler Sobolev norms.  The
gradient norm is a constructed continuous path, its time integral
controls H³, and the checked H³-tame estimate then propagates every
higher order on the same time interval. -/

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerMeanSobolevBoundedField EulerVolterraConvolution EulerContinuousTimeIntegral

variable {T : ℝ} {hT : 0 ≤ T}

def gradientNormPath (U : Evolution T hT) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => ‖finiteField (U.velocity t).derivative‖,
    (continuous_finiteField (fun t => (U.velocity t).derivative)
      (continuous_jetLp_derivative U.velocity U.velocity_continuous)).norm⟩

theorem gradientNormPath_nonneg (U : Evolution T hT) t :
    0 ≤ U.gradientNormPath t := by
  change 0 ≤ ‖finiteField (U.velocity t).derivative‖
  apply norm_nonneg _

theorem gradientNormPath_le_iff (U : Evolution T hT) t K :
    U.gradientNormPath t ≤ K ↔ ∀ x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K := by
  change ‖finiteField (U.velocity t).derivative‖ ≤ K ↔ _
  rw [BoundedContinuousFunction.norm_le_of_nonempty]
  simp [finiteField_apply]
  rfl

theorem pointwise_gradient_le (U : Evolution T hT) t x :
    ‖fderiv ℝ (U.velocity t).field x‖ ≤ U.gradientNormPath t :=
  (U.gradientNormPath_le_iff t _).1 le_rfl x

def gradientIntegral (U : Evolution T hT) (t : Icc (0 : ℝ) T) : ℝ :=
  realIntegral T hT U.gradientNormPath t

theorem gradientIntegral_nonneg (U : Evolution T hT) t :
    0 ≤ U.gradientIntegral t :=
  intervalIntegral.integral_nonneg_of_forall t.property.1
    (fun r => U.gradientNormPath_nonneg (projIcc 0 T hT r))

theorem gradientIntegral_le_const (U : Evolution T hT) K
    (hK : ∀ t x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K) t :
    U.gradientIntegral t ≤ K*(t : ℝ) := by
  calc
    _ ≤ ∫ _r in (0 : ℝ)..(t : ℝ), K :=
      intervalIntegral.integral_mono_on t.property.1 ((extendPath_continuous T hT U.gradientNormPath).intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) (fun r _ =>
          (U.gradientNormPath_le_iff (projIcc 0 T hT r) K).2 (hK _))
    _ = _ := by simp [intervalIntegral.integral_const,sub_zero]; ring

theorem integerEnergyDerivative_gradient (U : Evolution T hT) K
    t (hK : ∀ x, ‖fderiv ℝ (U.velocity t).field x‖ ≤ K) :
    U.integerEnergyDerivative 3 t ≤ gradientEnergyConstant*K*U.integerEnergyPath 3 t := by
  rw [integerEnergyDerivative,derivative_eq_eulerRhs]
  apply h3_energy_gradient _ _ K hK _ (U.solenoidal t) (U.gradient t)
  exact solenoidal_representative_divergence _ (U.solenoidal t) _ (U.velocity t).smooth
    (U.velocity t).toLp_ae

theorem h3_energy_gradientIntegral (U : Evolution T hT) t :
    wordEnergy 3 (U.velocity t) ≤ wordEnergy 3 (U.velocity ⟨0,le_rfl,hT⟩)*
      exp (gradientEnergyConstant*U.gradientIntegral t) := by
  simpa [extendPath,projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩),
    integerEnergyPath,ContinuousMap.coe_mk,gradientIntegral] using (variable_linear_stability T hT
        (extendPath T hT (U.integerEnergyPath 3))
        (fun r => U.integerEnergyDerivative 3 (projIcc 0 T hT r))
        gradientEnergyConstant U.gradientNormPath
        ((U.integerEnergyPath 3).continuous.comp continuous_projIcc).continuousOn (fun r hr ↦ show HasDerivWithinAt (extendPath T hT (U.integerEnergyPath 3))
            (U.integerEnergyDerivative 3 (projIcc 0 T hT r)) (Icc 0 T) r by
            simpa [projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨hr.1,hr.2.le⟩)] using (U.integerEnergy_hasDerivWithinAt 3 ⟨r,hr.1,hr.2.le⟩)) (fun r _hr ↦ (U.integerEnergyDerivative_gradient _ _ (U.pointwise_gradient_le _) : U.integerEnergyDerivative 3 (projIcc 0 T hT r) ≤
            gradientEnergyConstant*extendPath T hT U.gradientNormPath r*
              extendPath T hT (U.integerEnergyPath 3) r)) t)

def gradientH3Bound (U : Evolution T hT) (G : ℝ) : ℝ :=
  sqrt (wordEnergy 3 (U.velocity ⟨0,le_rfl,hT⟩)*exp (gradientEnergyConstant*G))

theorem wordBound_of_gradientIntegral (U : Evolution T hT) G
    (hG : ∀ t, U.gradientIntegral t ≤ G) t :
    WordBound 3 (U.gradientH3Bound G) (U.velocity t) := by
  intro n hn w
  apply (wordBound_sqrt_energy 3 (U.velocity t) n hn w).trans
  apply sqrt_le_sqrt
  exact (U.h3_energy_gradientIntegral t).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hG t) gradientEnergyConstant_nonneg))
      (wordEnergy_nonneg _ _))

theorem h3_tensorNorm_of_gradientIntegral (U : Evolution T hT) G
    (hG : ∀ t, U.gradientIntegral t ≤ G) t :
    tensorNorm 3 (U.velocity t) ≤ wordCount 3*U.gradientH3Bound G :=
  tensorNorm_le_wordCount _ 3 _ (U.wordBound_of_gradientIntegral G hG t)

end EulerOrdinarySobolev.Evolution
