module

public import NavierStokes.ComparatorDefinitions
public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Prod
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
open EuclideanSpace

@[expose] public section

/-!
# Coordinate and viscosity bridge to the periodic Clay statement

This module translates the project's physical differential operators to the
comparator's operators, and normalizes any positive viscosity to one. It uses
only the independent comparator definitions; no reference theorem is imported.
The application to the constructed candidate is in `ComparatorTheorem`.
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set Function InnerProductSpace ProblemStatement
open scoped ContDiff Laplacian RealInnerProductSpace

/-- Change the argument order from `(time, space)` to `space, time`. -/
def toComparator {V : Type*} (f : SpaceTime → V) : Space → ℝ → V :=
  fun x t => f (t, x)

/-- Change the argument order from `space, time` to `(time, space)`. -/
def fromComparator {V : Type*} (f : Space → ℝ → V) : SpaceTime → V :=
  fun z => f z.2 z.1

theorem divergence_eq v t x :
    spatialDivergence v t x = Comparator.divergence (fun y => v (t, y)) x := by
  rw [Comparator.divergence, LinearMap.trace_eq_sum_inner _ (basisFun (Fin 3) ℝ)]
  simp [spatialDivergence, spatialDerivative, coordinateVector,
    basisFun_apply, inner_single_left]

theorem gradient_eq p t x :
    pressureGradient p t x = gradient (fun y => p (t, y)) x := by
  apply ext_inner_left_basis (basisFun (Fin 3) ℝ).toBasis
  intro i
  simp [pressureGradient, coordinateVector, basisFun_apply,
    inner_gradient_right, inner_single_left, Pi.single_apply]

theorem laplacian_eq v t x
    (hv : ContDiff ℝ 2 (fun y => v (t, y))) :
    spatialLaplacian v t x = Δ (fun y => v (t, y)) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (basisFun (Fin 3) ℝ)]
  simp only [spatialLaplacian, spatialDerivative, basisFun_apply,
    coordinateVector]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply ((hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x : DifferentiableAt ℝ (fderiv ℝ (fun y => v (t, y))) x) (differentiableAt_const _)]
  simp

theorem temporalDerivative_eq v {t} (ht : 0 < t) x :
    temporalDerivative v t x = derivWithin (fun s => v (s, x)) (Ici 0) t := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  rfl

/-- Time change and amplitude change for a spacetime field. -/
def rescale {V : Type*} [SMul ℝ V] (a c : ℝ) (f : SpaceTime → V) : SpaceTime → V :=
  fun z => a • f (c * z.1, z.2)

theorem fromComparator_smooth {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space → ℝ → V} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (fromComparator f) futureDomain := hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun z hz => ⟨mem_univ _, hz.1⟩)

theorem toComparator_smooth {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : SpaceTime → V} (hf : ContDiffOn ℝ ∞ f futureDomain) :
    ContDiffOn ℝ ∞ (↿(toComparator f)) (univ ×ˢ Ici 0) := hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun z hz => ⟨hz.2, mem_univ _⟩)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem toComparator_jet_norm (f : VelocityField) m x
    {t} (ht : 0 ≤ t) :
    ‖iteratedFDerivWithin ℝ m (↿(toComparator f)) (univ ×ˢ Ici 0) (x, t)‖ =
      ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ := by
  change ‖iteratedFDerivWithin ℝ m (fun z => f (z.2, z.1))
    (univ ×ˢ Ici 0) (x, t)‖ = _
  have hs : UniqueDiffOn ℝ futureDomain :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  simpa [(show (LinearIsometryEquiv.prodComm ℝ Space ℝ) ⁻¹' futureDomain = univ ×ˢ Ici 0 by
      ext z
      simp [futureDomain, and_comm]), comp_def, Prod.swap] using
    (LinearIsometryEquiv.prodComm ℝ Space ℝ).norm_iteratedFDerivWithin_comp_right f hs
      (x := (x, t)) ⟨ht, mem_univ _⟩ m

/-- All real decay exponents follow from the nonnegative-exponent jet bounds. -/
theorem forceConditionPeriodic_of_decay {f : VelocityField}
    (hf : ContDiffOn ℝ ∞ f futureDomain)
    (hp : UnitSpatialPeriodsOn (Ici 0) f)
    (hd : ∀ m, ∀ K : ℝ, 0 ≤ K → ∃ C, 0 < C ∧
      ∀ t, 0 ≤ t → ∀ x,
        ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ ≤ C * (1 + t) ^ (-K)) :
    Comparator.ForceConditionPeriodic (toComparator f) := by
  refine ⟨⟨toComparator_smooth hf⟩, ?_, ?_⟩
  · intro t ht x i
    exact hp t ht x i
  · intro m K
    obtain ⟨C, hC, hb⟩ := hd m (max K 0) (le_max_right _ _)
    refine ⟨C, ?_⟩
    intro x t ht
    rw [toComparator_jet_norm f m x ht, div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : 0 ≤ 1 + t)]
    exact (hb t ht x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))) hC.le)

theorem zero_initial_condition :
    Comparator.InitialVelocityConditionPeriodic (fun _ : Space => (0 : Space)) := by
  refine ⟨⟨?_, contDiff_const⟩, ?_⟩
  · intro x
    exact Comparator.divergence_const 0 x
  · intro x i
    rfl

theorem rescale_spatialDerivative a c (v : VelocityField) t x :
    spatialDerivative (rescale a c v) t x = a • spatialDerivative v (c * t) x := congrFun (fderiv_const_smul_field (𝕜 := ℝ) a) x

theorem rescale_divergence a c (v : VelocityField) t x :
    spatialDivergence (rescale a c v) t x = a * spatialDivergence v (c * t) x := by
  simp [spatialDivergence, rescale_spatialDerivative, Finset.mul_sum]

theorem rescale_advection a c (v : VelocityField) t x :
    advection (rescale a c v) t x = a ^ 2 • advection v (c * t) x := by
  simp [advection, rescale_spatialDerivative, rescale, smul_smul, pow_two]

theorem rescale_gradient a c (p : PressureField) t x :
    pressureGradient (rescale a c p) t x = a • pressureGradient p (c * t) x := by
  unfold pressureGradient rescale
  simp only [← Pi.smul_def, fderiv_const_smul_field]
  simp [smul_smul, Finset.smul_sum]

theorem rescale_laplacian a c (v : VelocityField) t x :
    spatialLaplacian (rescale a c v) t x = a • spatialLaplacian v (c * t) x := by
  simp only [spatialLaplacian, rescale_spatialDerivative, smul_apply]
  simp only [← Pi.smul_def, fderiv_const_smul_field]
  simp [Finset.smul_sum]

theorem rescale_temporalDerivative a c (v : VelocityField) t x
    (hv : DifferentiableAt ℝ (fun s => v (s, x)) (c * t)) :
    temporalDerivative (rescale a c v) t x = (a * c) • temporalDerivative v (c * t) x := by
  change deriv (fun s => a • v (c * s, x)) t =
    (a * c) • deriv (fun s => v (s, x)) (c * t)
  simpa only [comp_def, Pi.smul_def, mul_one, smul_smul] using ((hv.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul c)).const_smul a).deriv

theorem smooth_space_slice {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : SpaceTime → V} (hv : ContDiffOn ℝ ∞ v futureDomain)
    {t} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => v (t, x)) := by
  rw [← contDiffOn_univ]
  exact hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩)

/-- The original project conventions for a global viscosity-one solution. -/
structure GlobalSolutionOne (f : VelocityField) (v : VelocityField) (p : PressureField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ v futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ p futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ici 0) v
  pressure_periodic : UnitSpatialPeriodsOn (Ici 0) p
  initial_velocity : ∀ x, v (0, x) = 0
  divergence_free : ∀ t, 0 ≤ t → ∀ x, spatialDivergence v t x = 0
  navier_stokes : ∀ t, 0 < t → ∀ x, navierStokesResidual v p t x = f (t, x)

theorem comparator_equation {ν} {u₀ : Space → Space} {f v : Space → ℝ → Space}
    {p : Space → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ f v p)
    {t} (ht : 0 < t) x :
    temporalDerivative (fromComparator v) t x + advection (fromComparator v) t x -
      ν • spatialLaplacian (fromComparator v) t x +
      pressureGradient (fromComparator p) t x = f x t := by
  rw [temporalDerivative_eq _ ht, laplacian_eq _ _ _ ((smooth_space_slice (fromComparator_smooth h.velocity_smooth) ht.le).of_le ((ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)), gradient_eq]
  change derivWithin (v x) (Ici 0) t + fderiv ℝ (v · t) x (v x t) -
    ν • Δ (v · t) x + gradient (p · t) x = f x t
  rw [h.navier_stokes x t ht.le]
  abel

end NavierStokes.ComparatorBridge
