module

public import Euler.TimeLp
public import Euler.WeightedCylinderEnergy
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Filter

@[expose] public section

/-! Uniform convergence of actual finite metric energies along continuous Hilbert-space paths. -/

noncomputable section

namespace EulerMetricPathConvergence

open MeasureTheory Set EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerPacketWeights
  EulerVolterraConvolution EulerTimeLp
open scoped Topology

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite family metric norm is continuous jointly in its actual bounded metric and field. -/
theorem familyMetricNorm_continuous :
    Continuous (fun p : (H →L[ℝ] H) × (I → H) => familyMetricNorm p.1 p.2) := by
  unfold familyMetricNorm familyEnergy
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  exact (continuous_fst.clm_apply ((continuous_apply i).comp continuous_snd)).inner
    ((continuous_apply i).comp continuous_snd)

/-- The actual finite-family metric norm along a continuous time path. -/
def metricPath (T : ℝ) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => familyMetricNorm (K t) (u t),
    familyMetricNorm_continuous.comp (K.continuous.prodMk u.continuous)⟩

/-- A finite weighted sum of actual metric-root paths. -/
def weightedMetricPath {A : Type*} [Fintype A] (T : ℝ)
    (w : A → C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : A → C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ∑ i, w i * metricPath T K (u i)

/-- A bundled finite metric path evaluates to its literal weighted metric-root sum. -/
theorem weightedMetricPath_apply {A} [Fintype A] T
    w K
    (u : A → C(Icc (0 : ℝ) T, I → H)) t :
    weightedMetricPath T w K u t = ∑ i, w i t * familyMetricNorm (K t) (u i t) := by simp [weightedMetricPath, ContinuousMap.sum_apply, ContinuousMap.mul_apply, metricPath, ContinuousMap.coe_mk]

/-- Every finite Gevrey metric sum passes uniformly through actual strong field approximations. -/
theorem weightedMetricPath_tendsto {A} [Fintype A] T
    w K
    (u : ℕ → A → C(Icc (0 : ℝ) T, I → H)) v
    (hu : ∀ i, Tendsto (u · i) atTop (𝓝 (v i))) :
    Tendsto (fun n => weightedMetricPath T w K (u n)) atTop
      (𝓝 (weightedMetricPath T w K v)) := tendsto_finsetSum Finset.univ (fun i _ =>
    ((fun (u : ℕ → C(Icc (0 : ℝ) T, I → H)) (v : C(Icc (0 : ℝ) T, I → H))
   (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) ↦ show Filter.Tendsto (fun n => metricPath T K (u n)) Filter.atTop (𝓝 (metricPath T K v)) by
        exact ((show Continuous (fun u : C(Icc (0 : ℝ) T, I → H) => metricPath T K u) by
            apply ContinuousMap.continuous_of_continuous_uncurry
            exact familyMetricNorm_continuous.comp
              ((K.continuous.comp continuous_snd).prodMk continuous_eval))).continuousAt.tendsto.comp hu) (fun n => u n i) (v i) (hu i)).const_mul (w i))

end EulerMetricPathConvergence
