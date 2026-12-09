module

public import Euler.LiftedTransportComponents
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
public import Init.Tactics
public import Euler.CylinderSobolevDensity

@[expose] public section

/-! Genuine metric transport energy on finite Sobolev fields, obtained by smooth convolution limits. -/

noncomputable section

namespace EulerSobolevMetricTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevL2Product
  EulerSobolevTransport EulerMollifierRepresentative EulerCylinderGradient
open scoped Topology ContDiff ENNReal NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Actual lifted transport is a bounded map H¹→L² for each fixed Hq velocity, q≥3. -/
def transportOperator {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) : SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i, (scalarProductBilinear period hq (velocityComponents κ m i) z).comp
    ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- The Sobolev transport operator is the literal sum of coefficient-times-coordinate-derivative products. -/
theorem transportOperator_apply {q} hq κ m
    (z : SobolevSpace period q) e :
    transportOperator period hq κ m z e = ∑ i,
      scalarProduct period hq (velocityComponents κ m i) z
        (value period (derivativeOperator period 0 i e)) := by aesop

/-- A smooth representative of an actual H¹ class has its full classical gradient in L². -/
theorem representative_fderiv_memLp (e : SobolevSpace period 1)
    g
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    MemLp (fun x => fderiv ℝ (localFieldLift period g x) 0) 2 (liftMeasure period) := by
  apply fieldFDeriv_memLp_of_coordinates period g hg
  intro i
  exact (Lp.memLp _).ae_eq (EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period e) (value period (derivativeOperator period 0 i e)) g he hg
    (derivativeOperator_hasDerivAt period i e))

/-- On any actual smooth representative, Sobolev transport equals the genuine classical lifted differential expression. -/
theorem transportOperator_eq_representative {q} hq κ m
    (z : SobolevSpace period q) e g
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    hDg
    (B : ℝ≥0) hzB :
    transportOperator period hq κ m z e =
      EulerRepresentativeMetricEvolution.liftedTransport period κ m g (value period z) hDg B hzB := by
  rw [transportOperator_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i =>
    scalarProduct period hq (velocityComponents κ m i) z (value period (derivativeOperator period 0 i e))),
    ae_all_iff.2 (fun i => scalarProduct_ae period hq (velocityComponents κ m i) z
      (value period (derivativeOperator period 0 i e))), ae_all_iff.2 (fun i ↦ EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
          (value period e) (value period (derivativeOperator period 0 i e)) g he hg
          (derivativeOperator_hasDerivAt period i e)),
    EulerRepresentativeMetricEvolution.liftedTransport_ae period κ m g (value period z) hDg B hzB]
    with x hA hC hD hB
  simp only [Finset.sum_apply] at hA
  simp only [hA, hB, ← velocityComponents_direction κ m (value period z x), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hC i, hD i, map_smul]
  rfl

/-- Metric transport cancellation extends from actual smooth convolutions to every H¹ field. -/
theorem metric_transport_bound {q} hq κ m
    (K : SmoothCoefficient period) (z : SobolevSpace period q) e
    (hsym : ∀ x v w, ⟪K.coefficient x v, w⟫_ℝ = ⟪v, K.coefficient x w⟫_ℝ)
    (hz : value period z ∈ divergenceFreeSpace period κ m)
    (B : ℝ≥0) (hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤ B) :
    |⟪K.operator (value period e), transportOperator period hq κ m z e⟫_ℝ| ≤
      (1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B) * ‖value period e‖ ^ 2 := by
  let E := fun n => sobolevMollifier period 1 n e
  let g := fun n => smoothMollifier period n (value period e)
  have hE := sobolevMollifier_tendsto period e
  have hEv := (valueOperator period 1).continuous.continuousAt.tendsto.comp hE
  have hT := (transportOperator period hq κ m z).continuous.continuousAt.tendsto.comp hE
  have hK := K.operator.continuous.continuousAt.tendsto.comp hEv
  have hC := (hK.inner (𝕜 := ℝ) hT).abs
  have hB := (hEv.norm.pow 2).const_mul
    ((1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B))
  apply le_of_tendsto_of_tendsto hC hB
  apply Filter.Eventually.of_forall
  intro n
  have hA := sobolevMollifier_representative period n e
  have hg := smoothMollifier_smooth period n (value period e)
  have hDg := representative_fderiv_memLp period (E n) (g n) hA hg
  have heq := transportOperator_eq_representative period hq κ m z (E n) (g n) hA hg hDg B hzB
  change |⟪K.operator (value period (E n)), transportOperator period hq κ m z (E n)⟫_ℝ| ≤ _
  simp only [heq]
  exact EulerRepresentativeMetricEvolution.metric_transport_inner_bound period κ m K.coefficient K.measurable
    (value period (E n)) (g n) (value period z) hA K.smooth hg hDg hsym hz
    K.bound K.firstBound B K.norm_bound K.norm_first hzB

end EulerSobolevMetricTransport
