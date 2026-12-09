module

public import NavierStokes.R3.CompactSchwartz
public import NavierStokes.R3.FourierTestDerivatives
public import NavierStokes.R3.PressureTemporalIdentity
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Complex

@[expose] public section

/-!
# Compact tests used in pressure recovery

Real compact smooth tests are embedded in the actual complex Schwartz space.
The differential operators commute with this embedding. The pressure identities
below continue to pair the physical pressure only with compact spatial tests.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.PressureRecovery
open scoped Topology BigOperators ContDiff

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicIntegration (spatialPartial)
open NavierStokes.PeriodicUniqueness
open Comparison (ComplexTest tensorDiff)
open ConservativeDifference HarmonicTestFunctionals

private theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by aesop

/-- The canonical complex Schwartz test associated to a real compact test. -/
def realTest (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ComplexTest :=
  CompactSchwartz.ofCompactSupport (fun x => (ψ x : ℂ))
    (ofRealCLM.contDiff.comp hψ)
    (hcψ.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp))

@[simp] theorem realTest_apply ψ hψ
    hcψ (x : Space) : realTest ψ hψ hcψ x = (ψ x : ℂ) := rfl

theorem partial_ofReal {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    i x :
    spatialPartial i (fun y => (ψ y : ℂ)) x = ((spatialPartial i ψ x : ℝ) : ℂ) := congrArg (fun L : Space →L[ℝ] ℂ => L (coordinateVector i)) ((Complex.ofRealCLM.hasFDerivAt.comp x
      (hψ.differentiable (by simp) x).hasFDerivAt).fderiv)

@[simp] theorem partialCLM_realTest ψ hψ
    hcψ i :
    partialCLM i (realTest ψ hψ hcψ) =
      realTest (spatialPartial i ψ) (spatial_partial_contDiff hψ i)
        (CompactEnergy.compact_partial hcψ i) := by
  ext x
  exact partial_ofReal hψ i x

@[simp] theorem laplacianCLM_realTest ψ hψ
    hcψ :
    laplacianCLM (realTest ψ hψ hcψ) =
      realTest (scalarLaplacian ψ) (scalarLaplacian_contDiff hψ) (compact_scalarLaplacian hcψ) := by
  ext x
  rw [laplacianCLM_apply, realTest_apply]
  simp [scalarLaplacian, ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change spatialPartial i (fun y => spatialPartial i (fun z => (ψ z : ℂ)) y) x = _
  rw [(funext (partial_ofReal hψ i) : (fun y => spatialPartial i (fun z => (ψ z : ℂ)) y) =
      (fun y => ((spatialPartial i ψ y : ℝ) : ℂ)))]
  exact partial_ofReal (spatial_partial_contDiff hψ i) i x

theorem partial_laplacian_realTest ψ hψ
    hcψ k :
    partialCLM k (laplacianCLM (realTest ψ hψ hcψ)) =
      laplacianCLM (partialCLM k (realTest ψ hψ hcψ)) := by
  rw [laplacianCLM_realTest ψ hψ hcψ,
    partialCLM_realTest (scalarLaplacian ψ) (scalarLaplacian_contDiff hψ)
      (compact_scalarLaplacian hcψ) k,
    partialCLM_realTest ψ hψ hcψ k,
    laplacianCLM_realTest (spatialPartial k ψ) (spatial_partial_contDiff hψ k)
      (CompactEnergy.compact_partial hcψ k)]
  ext x
  exact congrArg ofReal (partial_scalarLaplacian hψ k x)

/-- Compact harmonicity of a complex linear functional can be verified using
real scalar tests alone. -/
theorem compact_harmonic_of_real (F : ComplexTest →ₗ[ℂ] ℂ)
    (hreal : ∀ (ψ : Space → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ),
      F (laplacianCLM (realTest ψ hψ hcψ)) = 0) :
    ∀ ψ : ComplexTest, HasCompactSupport (ψ : Space → ℂ) → F (laplacianCLM ψ) = 0 := by
  intro ψ hcψ
  rw [(fun (ψ : ComplexTest)
      (hcψ : HasCompactSupport (ψ : Space → ℂ)) ↦ show ψ = realTest (fun x => (ψ x).re) (reCLM.contDiff.comp ψ.smooth')
        (hcψ.comp_left (g := re) (by simp)) +
        I • realTest (fun x => (ψ x).im) (imCLM.contDiff.comp ψ.smooth')
          (hcψ.comp_left (g := im) (by simp)) by
      ext x
      change ψ x = ((ψ x).re : ℂ) + I * ((ψ x).im : ℂ)
      apply Complex.ext <;> simp) ψ hcψ]
  simp [map_add, map_smul]
  rw [hreal (fun x => (ψ x).re) (reCLM.contDiff.comp ψ.smooth')
      (hcψ.comp_left (g := re) (by simp)),
    hreal (fun x => (ψ x).im) (imCLM.contDiff.comp ψ.smooth')
      (hcψ.comp_left (g := im) (by simp))]
  simp [smul_zero, add_zero]

/-- The differentiated pressure Poisson equation, still tested only against
compact smooth functions. The derivative order agrees with the Riesz symbol. -/
theorem gradient_poisson_test {T t} {u v : VelocityField}
    {p q : PressureField} {ψ}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (ht : t ∈ Ioo 0 T)
    (hdivu : ∀ s ∈ Ioo 0 T, ∀ x, spatialDivergence u s x = 0)
    (hdivv : ∀ s ∈ Ioo 0 T, ∀ x, spatialDivergence v s x = 0)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) k :
    (∫ x, spatialPartial k (fun y => (p - q) (t, y)) x * scalarLaplacian ψ x) =
      ∑ i, ∑ j,
        ∫ x, tensorDiff u v t i j x *
          spatialPartial i (spatialPartial j (spatialPartial k ψ)) x := by
  have hA := CompactEnergy.integral_mul_partial (scalarLaplacian_contDiff hψ) ((spatial_smooth hp (Ioo_subset_Icc_self ht)).sub
      (spatial_smooth hq (Ioo_subset_Icc_self ht)))
    (compact_scalarLaplacian hcψ) k
  change (∫ x, scalarLaplacian ψ x * spatialPartial k (fun y => (p - q) (t, y)) x) =
    -(∫ x, (p - q) (t, x) * spatialPartial k (scalarLaplacian ψ) x) at hA
  calc
    _ = -(∫ x, (p - q) (t, x) * spatialPartial k (scalarLaplacian ψ) x) := by
      calc
        _ = ∫ x, scalarLaplacian ψ x * spatialPartial k (fun y => (p - q) (t, y)) x :=
          integral_congr_ae (Eventually.of_forall (fun x => mul_comm _ _))
        _ = _ := hA
    _ = -(∫ x, (p - q) (t, x) * scalarLaplacian (spatialPartial k ψ) x) := by
      simp [partial_scalarLaplacian hψ]
    _ = ∑ i, ∑ j,
        ∫ x, tensorDiff u v t i j x *
          spatialPartial j (spatialPartial i (spatialPartial k ψ)) x := by
      rw [(weak_pressure_poisson (ψ := spatialPartial k ψ) hu hv hp hq ht hdivu hdivv hNS
          (spatial_partial_contDiff hψ k) (CompactEnergy.compact_partial hcψ k)), neg_neg]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [] with x
      rw [partial_comm (f := spatialPartial k ψ) (spatial_partial_contDiff hψ k) j i x]

/-- The compact physical pressure-gradient pairing is continuous at interior
times. Joint smoothness and the local equation suffice. -/
theorem pressure_gradient_pairing_continuousOn {T} {u v : VelocityField}
    {p q : PressureField} {ψ}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (hdivu : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence u t x = 0)
    (hdivv : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo 0 T, ∀ x,
      navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) k :
    ContinuousOn (fun t => ∫ x, spatialPartial k (fun y => (p - q) (t, y)) x * ψ x)
      (Ioo 0 T) := by
  apply (((PressureTemporalIdentity.component_test_continuousOn (hu.sub hv).continuousOn
      (scalarLaplacian_contDiff hψ).continuous (compact_scalarLaplacian hcψ) k).mono Ioo_subset_Icc_self).sub (PressureTemporalIdentity.component_time_test_continuousOn (hu.sub hv)
      hψ.continuous hcψ k) |>.add ((continuousOn_finsetSum _ (fun i _ => PressureTemporalIdentity.tensor_test_continuousOn
      hu.continuousOn hv.continuousOn (spatial_partial_contDiff hψ i).continuous
        (CompactEnergy.compact_partial hcψ i) k i) : ContinuousOn (fun t => ∑ i,
      ∫ x, tensorDiff u v t k i x * spatialPartial i ψ x) (Icc 0 T)).mono Ioo_subset_Icc_self)).congr
  intro t ht
  exact weak_pressure_gradient_on_slab hu hv hp hq ht (hdivu t ht) (hdivv t ht) (hNS t ht)
    hψ hcψ k

end NavierStokesR3.PressureRecovery
