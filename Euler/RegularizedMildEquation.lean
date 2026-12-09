module

public import Euler.HeatRegularizedPaths
public import Euler.SobolevHeatDerivativeCommutation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
open Filter

@[expose] public section

/-! Genuine heat regularizations of the constructed mild solution satisfy the differentiated heat equation. -/

noncomputable section

namespace EulerRegularizedMildEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerSobolevLaplacian EulerHeatRegularizedPaths
  EulerMildWordEquation EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual three-derivative heat regularization of an H¹ mild state. -/
def regularizedState (T : ℝ) (n : ℕ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 3) :=
  mapPath period T ((heatRegularizer period 0 n).comp (truncateOperator period 0)) u

/-- The same genuine heat regularization of the source, retained at the gradient-energy source order. -/
def regularizedForcing (T : ℝ) (n : ℕ) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1) :=
  mapPath period T ((restrictOperator period (by norm_num : 1 ≤ 3)).comp (heatRegularizer period 0 n)) f

/-- The regularized state converges uniformly in its original actual H¹ topology. -/
theorem regularizedState_low_tendsto T u :
    Tendsto (fun n => (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (regularizedState period T n u)) atTop (𝓝 u) := by
  have h := (pathHeat_continuous period T u).continuousAt.tendsto.comp regularizerVariance_tendsto
  rw [(show pathHeat period 1 T 0 u = u by
      apply ContinuousMap.ext
      intro t
      exact heatOperator_zero period (u t))] at h
  simpa [(fun T n u ↦ show (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (regularizedState period T n u) = pathHeat period 1 T (regularizerVariance n) u by
      apply ContinuousMap.ext
      intro t
      apply value_injective period
      change value period (restrictOperator period (by norm_num : 1 ≤ 3)
        (heatRegularizer period 0 n (truncateOperator period 0 (u t)))) =
          value period (heatOperator period 1 (regularizerVariance n) (u t))
      simp only [value_restrictOperator, heatRegularizer_value, value_truncateOperator, heatOperator_value]), Function.comp_def] using h

/-- The regularized forcing converges uniformly in actual L², with no source derivative premise. -/
theorem regularizedForcing_value_tendsto T f :
    Tendsto (fun n => (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedForcing period T n f)) atTop
      (𝓝 ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) := by
  have h := (pathHeat_continuous period T f).continuousAt.tendsto.comp regularizerVariance_tendsto
  rw [(show pathHeat period 0 T 0 f = f by
      apply ContinuousMap.ext
      intro t
      exact heatOperator_zero period (f t))] at h
  simpa [(fun T n f ↦ show (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedForcing period T n f) =
        (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
          (pathHeat period 0 T (regularizerVariance n) f) by
      apply ContinuousMap.ext
      intro t
      change value period (restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n (f t))) =
        value period (heatOperator period 0 (regularizerVariance n) (f t))
      simp only [value_restrictOperator, heatRegularizer_value, heatOperator_value]), Function.comp_def] using (((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.continuousAt.tendsto.comp h)

/-- The first derivative of the genuine regularizer, as a bounded heat-commuting block. -/
def regularizerFirst (n : ℕ) (i : Fin 4) : SobolevSpace period 0 →L[ℝ] SobolevSpace period 2 :=
  (derivativeOperator period 2 i).comp (heatRegularizer period 0 n)

/-- The regularized first derivative has the exact commuting Laplacian value. -/
theorem regularizerFirst_laplacian n i x :
    laplacianEvaluation period 2 (by norm_num) (regularizerFirst period n i x) =
      value period (derivativeOperator period 0 i (laplacianOperator period 1 (heatRegularizer period 0 n x))) := by
  rw [← laplacianOperator_value]
  apply congrArg (value period) (laplacian_derivative period i (heatRegularizer period 0 n x))

/-- Actual derivative evaluation is linear in a scaled sum. -/
theorem value_derivative_smul_add i (ν : ℝ) (a b : SobolevSpace period 1) :
    value period (derivativeOperator period 0 i (ν • a+b)) =
      ν • value period (derivativeOperator period 0 i a) + value period (derivativeOperator period 0 i b) := by aesop

/-- The exact algebraic form of the regularized first-word heat right-hand side. -/
theorem regularizerFirst_rhs n i (ν : ℝ)
    (u : SobolevSpace period 1) f :
    ν • laplacianEvaluation period 2 (by norm_num) (regularizerFirst period n i (truncateOperator period 0 u)) +
      value period (regularizerFirst period n i f) =
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (heatRegularizer period 0 n (truncateOperator period 0 u)) +
          restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n f))) := by
  have regularizerFirst_source (x : SobolevSpace period 0) :
   value period (regularizerFirst period n i x) =
   value period (derivativeOperator period 0 i
   (restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n x))) := rfl
  simp only [regularizerFirst_laplacian period n i (truncateOperator period 0 u), regularizerFirst_source f]
  exact (value_derivative_smul_add period i ν _ _).symm

/-- Every genuine spatial heat regularization of the actual mild solution satisfies the first-word heat equation used in maximal regularity. -/
theorem regularizedState_first_time_derivative T hT ν hν
    u₀ (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    u
    (hsol : ∀ t,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r)))
    n t (ht : t ∈ Ioo 0 T) i :
    HasDerivAt (fun s => value period (derivativeOperator period 2 i
      (extendPath T hT (regularizedState period T n u) s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (regularizedState period T n u) t) +
          extendPath T hT (regularizedForcing period T n f) t))) t := by
  change HasDerivAt _ (value period (derivativeOperator period 0 i
    (ν • laplacianOperator period 1 (heatRegularizer period 0 n (truncateOperator period 0 (u (projIcc 0 T hT t)))) +
      restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n (f (projIcc 0 T hT t)))))) t
  rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
  exact ((viscous_mild_block_hasDerivAt period (by norm_num : 2 ≤ 2)
      (regularizerFirst period n i) ((fun n i v x ↦ show regularizerFirst period n i (heatOperator period 0 v x) =
          heatOperator period 2 v (regularizerFirst period n i x) by
          change derivativeOperator period 2 i (heatRegularizer period 0 n (heatOperator period 0 v x)) = _
          simp only [heatRegularizer_heat, derivative_heat]
          rfl) n i) ν hν T hT u₀
      (fun t _ => f t) (f.continuous.comp continuous_fst : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period 1 => f p.1)) u hsol t ht).congr_deriv (regularizerFirst_rhs period n i ν (u ⟨t, ht.1.le, ht.2.le⟩) (f ⟨t, ht.1.le, ht.2.le⟩)))

end EulerRegularizedMildEquation
