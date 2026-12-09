module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
open EuclideanSpace

@[expose] public section

/-!
# The ordinary three-dimensional solenoidal space for the mean inverse

This is the actual Lebesgue L² space on R³. Its solenoidal subspace is defined
by orthogonality to genuine compactly supported smooth gradients, and the weak
divergence test characterization is proved. The projected coefficient inverse
below acts on this space, rather than on the lifted cylinder used by the
oscillatory correction construction.
-/

noncomputable section

namespace EulerMeanSolenoidal

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerCoerciveProjection
  EulerLiftedPressure
open scoped ContDiff ENNReal NNReal

abbrev L2 := Lp Space 2 (volume : Measure Space)

theorem contDiff_gradient {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) := (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.fderiv_right (m := ∞) (by simp))

theorem compactSupport_gradient {φ : Space → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) := (hφ.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ Space).symm)

theorem gradient_memLp {φ : Space → ℝ}
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    MemLp (gradient φ) 2 (volume : Measure Space) :=
  (contDiff_gradient hs).continuous.memLp_of_hasCompactSupport (compactSupport_gradient hc)

def testGradient (φ : Space → ℝ) (hc : HasCompactSupport φ)
    (hs : ContDiff ℝ ∞ φ) : L2 :=
  (gradient_memLp hc hs).toLp (gradient φ)

theorem testGradient_ae φ hc
    hs : testGradient φ hc hs =ᵐ[volume] gradient φ :=
  (gradient_memLp hc hs).coeFn_toLp

def gradientGenerators : Set L2 :=
  {g | ∃ φ : Space → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
    g =ᵐ[volume] gradient φ}

def gradientSpace : Submodule ℝ L2 :=
  (Submodule.span ℝ gradientGenerators).topologicalClosure

theorem gradientSpace_closed : IsClosed (gradientSpace : Set L2) :=
  (Submodule.span ℝ gradientGenerators).isClosed_topologicalClosure

instance : CompleteSpace gradientSpace := gradientSpace_closed.completeSpace_coe

def solenoidalSpace : Submodule ℝ L2 := gradientSpace.orthogonal

instance : CompleteSpace solenoidalSpace :=
  gradientSpace.isClosed_orthogonal.completeSpace_coe

theorem testGradient_mem φ hc
    hs : testGradient φ hc hs ∈ gradientSpace :=
  (Submodule.span ℝ gradientGenerators).le_topologicalClosure
    (Submodule.subset_span ⟨φ, hc, hs, testGradient_ae φ hc hs⟩)

theorem weak_divergence_test {u} (hu : u ∈ solenoidalSpace)
    (φ : Space → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∫ x, ⟪gradient φ x, u x⟫_ℝ = 0 := by
  have h := hu (testGradient φ hc hs) (testGradient_mem φ hc hs)
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [testGradient_ae φ hc hs] with x hx
  rw [hx]

/-- Orthogonality is equivalent to the ordinary distributional divergence test. -/
theorem mem_solenoidal_iff u : u ∈ solenoidalSpace ↔
    ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x, ⟪gradient φ x, u x⟫_ℝ = 0 := by
  constructor
  · exact fun hu => weak_divergence_test hu
  · intro hu
    let K := (innerSL ℝ u).ker
    have hg : Submodule.span ℝ gradientGenerators ≤ K := by
      apply Submodule.span_le.2
      rintro g ⟨φ, hc, hs, hg⟩
      change ⟪u, g⟫_ℝ = 0
      rw [real_inner_comm, L2.inner_def]
      calc
        (∫ x, ⟪g x, u x⟫_ℝ) = ∫ x, ⟪gradient φ x, u x⟫_ℝ := by
          apply integral_congr_ae
          filter_upwards [hg] with x hx
          rw [hx]
        _ = 0 := hu φ hc hs
    have hA : gradientSpace ≤ K := by
      apply ((Submodule.span ℝ gradientGenerators).topologicalClosure_minimal hg
        (innerSL ℝ u).isClosed_ker)
    intro g hg
    rw [real_inner_comm]
    exact hA hg

def solenoidalProjection : L2 →L[ℝ] L2 := solenoidalSpace.starProjection

theorem solenoidalProjection_mem u :
    solenoidalProjection u ∈ solenoidalSpace := solenoidalSpace.starProjection_apply_mem u

theorem solenoidalProjection_apply_norm_le u : ‖solenoidalProjection u‖ ≤ ‖u‖ :=
  solenoidalSpace.norm_starProjection_apply_le u

theorem solenoidal_orthogonal : solenoidalSpace.orthogonal = gradientSpace :=
  gradientSpace.orthogonal_orthogonal

/-- The pressure component of the ordinary Helmholtz decomposition. -/
theorem sub_solenoidalProjection_mem_gradient u :
    u - solenoidalProjection u ∈ gradientSpace := by
  simp only [← solenoidal_orthogonal]
  exact solenoidalSpace.sub_starProjection_mem_orthogonal u

theorem solenoidalProjection_eq_zero_iff u :
    solenoidalProjection u = 0 ↔ u ∈ gradientSpace := by
  change u ∈ solenoidalSpace.starProjection.ker ↔ u ∈ gradientSpace
  simp only [Submodule.ker_starProjection, solenoidal_orthogonal]

theorem pressure_pairing_zero {p u} (hp : p ∈ gradientSpace)
    (hu : u ∈ solenoidalSpace) : ⟪p, u⟫_ℝ = 0 := hu p hp

section ClassicalFields

open EulerVectorCalculus

/-- Classical integration by parts against a compact smooth test, on R³. -/
theorem gradient_test_integration_by_parts u
    (hu : ContDiff ℝ ∞ u) φ
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪gradient φ x, u x⟫_ℝ) = -∫ x, φ x * divergence u x := by
  let ui (i : Fin 3) (x : Space) := u x i
  have hui (i : Fin 3) : ContDiff ℝ ∞ (ui i) :=
    (proj i : Space →L[ℝ] ℝ).contDiff.comp hu
  have hi₁ (i : Fin 3) : Integrable (fun x => partialDerivative φ i x * ui i x) :=
    ((contDiff_partialDerivative φ hs i).continuous.mul (hui i).continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply (𝕜 := ℝ) (single i 1)).mul_right)
  have hi₂ (i : Fin 3) : Integrable (fun x => φ x * partialDerivative (ui i) i x) :=
    (hs.continuous.mul (contDiff_partialDerivative _ (hui i) i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  simp_rw [(fun x ↦ show ⟪gradient φ x, u x⟫_ℝ =
      ∑ i, partialDerivative φ i x * ui i x by
      rw [inner_gradient_left]
      have hre : ∑ i, u x i • (single i 1 : Space) = u x := by
        simpa [basisFun_repr, basisFun_apply] using
          (basisFun (Fin 3) ℝ).sum_repr (u x)
      calc
        fderiv ℝ φ x (u x) =
            fderiv ℝ φ x (∑ i, u x i • single i 1) :=
          congrArg (fderiv ℝ φ x) hre.symm
        _ = ∑ i, partialDerivative φ i x * ui i x := by
          simp [map_sum, map_smul, smul_eq_mul, partialDerivative, ui, mul_comm]), (fun x ↦ show φ x * divergence u x =
      ∑ i, φ x * partialDerivative (ui i) i x by
      rw [divergence_eq_coordinate_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact (fderiv_coordinate u x ((hu.differentiable (by simp)).differentiableAt)
        i (single i 1)).symm)]
  rw [integral_finsetSum _ (fun i _ => hi₁ i),
    integral_finsetSum _ (fun i _ => hi₂ i)]
  simp [(fun i ↦ show (∫ x, partialDerivative φ i x * ui i x) =
      -∫ x, φ x * partialDerivative (ui i) i x by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure Space)) (v := single i 1)
        (hi₁ i) (hi₂ i)
        ((hs.continuous.mul (hui i).continuous).integrable_of_hasCompactSupport hc.mul_right)
        (fun x _ => (hs.differentiable (by simp)).differentiableAt)
        (fun x _ => ((hui i).differentiable (by simp)).differentiableAt)
      change (∫ x, φ x * partialDerivative (ui i) i x) =
        -∫ x, partialDerivative φ i x * ui i x at h
      linarith), Finset.sum_neg_distrib]

/-- A classical divergence-free L² field lies in the actual closed mean space. -/
theorem smooth_mem_solenoidal (u : Space → Space) (hu : ContDiff ℝ ∞ u)
    (hLp : MemLp u 2 (volume : Measure Space))
    (hdiv : ∀ x, divergence u x = 0) : hLp.toLp u ∈ solenoidalSpace := by
  apply (mem_solenoidal_iff _).2
  intro φ hc hs
  calc
    (∫ x, ⟪gradient φ x, hLp.toLp u x⟫_ℝ) = ∫ x, ⟪gradient φ x, u x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with x hx
      rw [hx]
    _ = -∫ x, φ x * divergence u x := gradient_test_integration_by_parts u hu φ hc hs
    _ = 0 := by simp [hdiv, mul_zero, integral_zero, neg_zero]

/-- In particular, every smooth L² curl is solenoidal in the ordinary space. -/
theorem curl_mem_solenoidal ψ
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hLp : MemLp (curl ψ) 2 (volume : Measure Space)) :
    hLp.toLp (curl ψ) ∈ solenoidalSpace := by simp_all [smooth_mem_solenoidal, contDiff_curl, divergence_curl]

end ClassicalFields

section CoefficientInverse

variable (A : Space → Space →L[ℝ] Space)
  (hA : AEStronglyMeasurable A (volume : Measure Space))
  (C : ℝ≥0) (hbound : ∀ x, ‖A x‖ ≤ C)
  (c : ℝ) (hc : 0 < c)
  (hpositive : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ)

end CoefficientInverse

end EulerMeanSolenoidal
