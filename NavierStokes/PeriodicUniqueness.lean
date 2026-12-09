module

public import NavierStokes.PeriodicIntegration
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import NavierStokes.ProblemStatement
open EuclideanSpace

@[expose] public section

/-!
# Classical uniqueness for periodic Navier--Stokes fields

The differential operators are those of `ProblemStatement`. The energy
estimate is derived from the equations and periodic integration by parts.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff InnerProductSpace

namespace NavierStokes.PeriodicUniqueness
open scoped Topology BigOperators ContDiff InnerProductSpace

open ProblemStatement

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by aesop

noncomputable def slab (a b : ℝ) : Set SpaceTime := Icc a b ×ˢ univ

theorem spatial_smooth {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b t} {u : SpaceTime → V} (hu : ContDiffOn ℝ ∞ u (slab a b))
    (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (fun x => u (t, x)) :=
  hu.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x => show (t, x) ∈ slab a b from ⟨ht, mem_univ x⟩)

theorem smooth_at_interior {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b t} {u : SpaceTime → V} (hu : ContDiffOn ℝ ∞ u (slab a b))
    (ht : t ∈ Ioo a b) x : ContDiffAt ℝ ∞ u (t, x) :=
  hu.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)

theorem spatialDerivative_sub {u v} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t, x))) x :
    spatialDerivative (u - v) t x = spatialDerivative u t x - spatialDerivative v t x :=
  fderiv_fun_sub (hu.differentiable (by simp) x)
    (hv.differentiable (by simp) x)

theorem spatialDivergence_sub {u v} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t, x))) x :
    spatialDivergence (u - v) t x = spatialDivergence u t x - spatialDivergence v t x := by
  simp [spatialDivergence, spatialDerivative_sub hu hv,
    _root_.sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]

theorem advection_difference {u v} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t, x))) x :
    advection u t x - advection v t x =
      spatialDerivative u t x ((u - v) (t, x)) +
        spatialDerivative (u - v) t x (v (t, x)) := by
  simp only [advection, spatialDerivative_sub hu hv, Pi.sub_apply,
    map_sub, _root_.sub_apply]
  abel

/-- Subtract the actual Navier--Stokes residuals, retaining the favorable
transport decomposition `Du(w) + Dw(v)`. -/
theorem difference_equation {u v} {p q} {t} {x}
    (hu : ContDiff ℝ ∞ (fun y => u (t, y)))
    (hv : ContDiff ℝ ∞ (fun y => v (t, y)))
    (hp : ContDiff ℝ ∞ (fun y => p (t, y)))
    (hq : ContDiff ℝ ∞ (fun y => q (t, y)))
    (htu : DifferentiableAt ℝ (fun s => u (s, x)) t)
    (htv : DifferentiableAt ℝ (fun s => v (s, x)) t)
    (hNS : navierStokesResidual u p t x = navierStokesResidual v q t x) :
    temporalDerivative (u - v) t x = spatialLaplacian (u - v) t x -
      spatialDerivative u t x ((u - v) (t, x)) -
      spatialDerivative (u - v) t x (v (t, x)) - pressureGradient (p - q) t x := by
  rw [(fun {u v : VelocityField} {t : ℝ} {x : Space}
      (hu : DifferentiableAt ℝ (fun s : ℝ => u (s, x)) t)
      (hv : DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t) ↦ show temporalDerivative (u - v) t x = temporalDerivative u t x - temporalDerivative v t x by
      unfold temporalDerivative
      rw [show (fun s => (u - v) (s, x)) = (fun s => u (s, x) - v (s, x)) from rfl,
        fderiv_fun_sub hu hv]
      rfl) htu htv, (fun {u v : VelocityField} {t : ℝ}
      (hu : ContDiff ℝ ∞ (fun x : Space => u (t, x)))
      (hv : ContDiff ℝ ∞ (fun x : Space => v (t, x))) x ↦ show spatialLaplacian (u - v) t x = spatialLaplacian u t x - spatialLaplacian v t x by
      unfold spatialLaplacian
      simp_rw [spatialDerivative_sub hu hv, _root_.sub_apply]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [spatialDerivative]
      rw [fderiv_fun_sub (((hu.fderiv_right infty_add_one_le).clm_apply
          (contDiff_const : ContDiff ℝ ∞ (fun _ => coordinateVector i))).differentiable
            (by simp) x) (((hv.fderiv_right infty_add_one_le).clm_apply
          (contDiff_const : ContDiff ℝ ∞ (fun _ => coordinateVector i))).differentiable
            (by simp) x)]
      rfl) hu hv,
    (fun {p q : PressureField} {t : ℝ}
      (hp : ContDiff ℝ ∞ (fun x : Space => p (t, x)))
      (hq : ContDiff ℝ ∞ (fun x : Space => q (t, x))) x ↦ show pressureGradient (p - q) t x = pressureGradient p t x - pressureGradient q t x by
        unfold pressureGradient
        simp [Pi.sub_apply, (fderiv_fun_sub (hp.differentiable (by simp) x)
            (hq.differentiable (by simp) x)), _root_.sub_apply, sub_smul,
          Finset.sum_sub_distrib]) hp hq]
  unfold navierStokesResidual at hNS
  have heq := sub_eq_zero.2 hNS
  rw [show temporalDerivative u t x + advection u t x - spatialLaplacian u t x +
      pressureGradient p t x -
      (temporalDerivative v t x + advection v t x - spatialLaplacian v t x +
        pressureGradient q t x) =
      temporalDerivative u t x - temporalDerivative v t x +
        (advection u t x - advection v t x) -
        (spatialLaplacian u t x - spatialLaplacian v t x) +
        (pressureGradient p t x - pressureGradient q t x) by abel, (advection_difference hu hv x)] at heq
  apply sub_eq_zero.1
  convert! heq using 1
  abel

/-- The only indefinite energy term is controlled by the operator norm of
the first velocity gradient. -/
theorem nonlinear_energy_bound (A : Space →L[ℝ] Space) w {B}
    (hB : ‖A‖ ≤ B) : -⟪w, A w⟫_ℝ ≤ B * ‖w‖ ^ 2 := by
  calc
    -⟪w, A w⟫_ℝ ≤ |⟪w, A w⟫_ℝ| := neg_le_abs _
    _ ≤ ‖w‖ * ‖A w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖A‖ * ‖w‖) := mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg w)
    _ ≤ ‖w‖ * (B * ‖w‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB (norm_nonneg w)) (norm_nonneg w)
    _ = B * ‖w‖ ^ 2 := by ring

/-- Compactness supplies the spatial-gradient bound used by the energy
estimate; it is a conclusion from smoothness, not an input to uniqueness. -/
theorem exists_gradient_bound {a b} (hab : a < b) {u : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) {K} (hK : IsCompact K) :
    ∃ B, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ K, ‖spatialDerivative u t x‖ ≤ B := by
  obtain ⟨B, hA, hB⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn (((hu.fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ : UniqueDiffOn ℝ (slab a b)) infty_add_one_le).continuousOn).mono (fun z hz => ⟨hz.1, mem_univ z.2⟩) : ContinuousOn (fderivWithin ℝ u (slab a b)) (Icc a b ×ˢ K))).isBounded.exists_pos_norm_le
  refine ⟨B, hA, ?_⟩
  intro t ht x hx
  apply ContinuousLinearMap.opNorm_le_bound _ hA.le
  intro w
  rw [(fun {a b t : ℝ} {u : VelocityField}
      (hu : ContDiffOn ℝ ∞ u (slab a b)) (ht : t ∈ Icc a b) x ↦ show spatialDerivative u t x =
        (fderivWithin ℝ u (slab a b) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space) by
      exact (show HasFDerivAt (fun y => u (t, y))
          ((fderivWithin ℝ u (slab a b) (t, x)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space)) x by simpa [Function.comp_def, hasFDerivWithinAt_univ] using (((hu.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt).comp x (s := univ) (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
                (fun y _ => show (t, y) ∈ slab a b from ⟨ht, mem_univ y⟩))).fderiv) hu ht x, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  calc
    ‖(fderivWithin ℝ u (slab a b) (t, x)) (0, w)‖ ≤
        ‖fderivWithin ℝ u (slab a b) (t, x)‖ * ‖((0 : ℝ), w)‖ :=
      (fderivWithin ℝ u (slab a b) (t, x)).le_opNorm _
    _ ≤ B * ‖((0 : ℝ), w)‖ := mul_le_mul_of_nonneg_right
      (hB _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩) (norm_nonneg _)
    _ = B * ‖w‖ := by simp

/-- Reconstruction in the standard Euclidean coordinate basis. -/
theorem sum_coordinates (x : Space) :
    (∑ i, x i • coordinateVector i) = x := by
  apply (equiv (Fin 3) ℝ).injective
  ext j
  change (proj j) (∑ i, x i • coordinateVector i) = x j
  simp [map_sum, map_smul]
  simp [coordinateVector]

/-- Unit coordinate periods imply invariance under every integer lattice
translation; no quotient or fundamental-domain claim is assumed. -/
theorem periodic_lattice {W} {f : Space → W}
    (hf : ∀ i, Function.Periodic f (coordinateVector i))
    (n : Fin 3 → ℤ) : Function.Periodic f (∑ i, n i • coordinateVector i) := by
  exact (fun s ↦ show Function.Periodic f (∑ i ∈ s, n i • coordinateVector i) by
      induction s using Finset.induction_on with
      | empty => simp [Function.Periodic]
      | @insert i s his ih =>
        simpa [Finset.sum_insert his] using ((hf i).zsmul (n i)).add_period ih) Finset.univ

/-- Each point has a representative in the unit cube with the same value
under every function having the three unit coordinate periods. -/
theorem exists_cube_representative {W} {f : Space → W}
    (hf : ∀ i, Function.Periodic f (coordinateVector i)) x :
    ∃ y : Space, (∀ i, y i ∈ Icc (0 : ℝ) 1) ∧ f y = f x := by
  let y : Space := (equiv (Fin 3) ℝ).symm (fun i => Int.fract (x i))
  refine ⟨y, (fun i =>
      ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩ : ∀ i, y i ∈ Icc (0 : ℝ) 1), ?_⟩
  rw [(show x = y + ∑ i, (⌊x i⌋ : ℤ) • coordinateVector i by
      apply (equiv (Fin 3) ℝ).injective
      ext j
      change x j = (proj j) (y + ∑ i, (⌊x i⌋ : ℤ) • coordinateVector i)
      simp [map_add, map_sum, map_zsmul]
      simp [y, coordinateVector, Int.fract_add_floor])]
  exact ((periodic_lattice hf (⌊x ·⌋)) y).symm

theorem spatial_partial_contDiff {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space → V} (hf : ContDiff ℝ ∞ f) i :
    ContDiff ℝ ∞ (fderiv ℝ f · (coordinateVector i)) :=
  (hf.fderiv_right infty_add_one_le).clm_apply contDiff_const

theorem component_contDiff {f : Space → Space} (hf : ContDiff ℝ ∞ f) j :
    ContDiff ℝ ∞ (f · j) :=
  (proj j : Space →L[ℝ] ℝ).contDiff.comp hf

theorem fderiv_component {f : Space → Space} (hf : ContDiff ℝ ∞ f)
    j x v :
    fderiv ℝ (f · j) x v = fderiv ℝ f x v j := congrArg (fun A : Space →L[ℝ] ℝ => A v) (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv)

theorem fderiv_apply_eq_sum f x v :
    fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (coordinateVector i) := by
  conv_lhs => rw [← sum_coordinates v]
  simp [map_sum, map_smul, smul_eq_mul]

theorem fderiv_normsq {f : Space → Space} (hf : ContDiff ℝ ∞ f) x v :
    fderiv ℝ (‖f ·‖ ^ 2) x v = 2 * ⟪f x, fderiv ℝ f x v⟫_ℝ := by
  rw [((hf.differentiable (by simp) x).hasFDerivAt.norm_sq).fderiv]
  simp

theorem fderiv_inner {f g : Space → Space} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    x v :
    fderiv ℝ (fun y => ⟪f y, g y⟫_ℝ) x v =
      ⟪f x, fderiv ℝ g x v⟫_ℝ + ⟪fderiv ℝ f x v, g x⟫_ℝ := by
  rw [((hf.differentiable (by simp) x).hasFDerivAt.inner ℝ
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

/-- The pressure term paired with a vector is its scalar directional
derivative. This uses exactly the gradient definition in the target. -/
theorem inner_pressureGradient p t x w :
    ⟪w, pressureGradient p t x⟫_ℝ = fderiv ℝ (fun y => p (t, y)) x w := by
  rw [fderiv_apply_eq_sum]
  simp [pressureGradient, inner_sum, inner_smul_right, coordinateVector,
    inner_single_right, RCLike.conj_to_real, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy_density_derivative {u} {t} {x}
    (hu : DifferentiableAt ℝ (fun s => u (s, x)) t) :
    HasDerivAt (fun s => ‖u (s, x)‖ ^ 2)
      (2 * ⟪u (t, x), temporalDerivative u t x⟫_ℝ) t :=
  hu.hasDerivAt.norm_sq

open PeriodicIntegration

/-- Scalar transport integration by parts, derived from the three
coordinate identities on the unit cube. -/
theorem cubeIntegral_fderiv_apply {f} {v}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hpf : UnitPeriods f) (hpv : UnitPeriods v) :
    cubeIntegral (fun x => fderiv ℝ f x (v x)) =
      -cubeIntegral (fun x => f x * ∑ i, spatialPartial i v x i) := by
  rw [(show (fun x => fderiv ℝ f x (v x)) =
      (fun x => ∑ i, v x i * spatialPartial i f x) by
      funext x
      exact fderiv_apply_eq_sum f x (v x)), (show (fun x => f x * ∑ i, spatialPartial i v x i) =
      (fun x => ∑ i, f x * spatialPartial i v x i) by
      funext x
      exact Finset.mul_sum _ _ _)]
  dsimp [spatialPartial]
  rw [cubeIntegral_sum Finset.univ _ (fun i _ =>
      (component_contDiff hv i).continuous.fun_mul (spatial_partial_contDiff hf i).continuous),
    cubeIntegral_sum Finset.univ _ (fun i _ =>
      hf.continuous.fun_mul (component_contDiff (spatial_partial_contDiff hv i) i).continuous),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa [spatialPartial, fderiv_component hv] using (cubeIntegral_mul_partial ((component_contDiff hv i).of_le (nat_le_infty 1))
      (hf.of_le (nat_le_infty 1)) ((fun {f : Space → Space} hf j ↦ show UnitPeriods (f · j) by
          intro x i
          exact congrArg (fun v => v j) (hf x i)) hpv i) hpf i)

theorem cubeIntegral_fderiv_apply_zero {f : Space → ℝ} {v : Space → Space}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hpf : UnitPeriods f) (hpv : UnitPeriods v)
    (hdiv : ∀ x, (∑ i, spatialPartial i v x i) = 0) :
    cubeIntegral (fun x => fderiv ℝ f x (v x)) = 0 := by
  rw [cubeIntegral_fderiv_apply hf hv hpf hpv]
  simp [hdiv, mul_zero, cubeIntegral_zero, neg_zero]

theorem spatialLaplacian_contDiff {w} {t}
    (hw : ContDiff ℝ ∞ (fun x => w (t, x))) :
    ContDiff ℝ ∞ (spatialLaplacian w t) := by
  change ContDiff ℝ ∞ (fun x => ∑ i,
    spatialPartial i (spatialPartial i (fun y => w (t, y))) x)
  exact ContDiff.sum fun i _ => spatial_partial_contDiff (spatial_partial_contDiff hw i) i

theorem pressureGradient_contDiff {p} {t}
    (hp : ContDiff ℝ ∞ (fun x => p (t, x))) :
    ContDiff ℝ ∞ (pressureGradient p t) := by
  change ContDiff ℝ ∞ (fun x => ∑ i,
    spatialPartial i (fun y => p (t, y)) x • coordinateVector i)
  exact ContDiff.sum fun i _ => (spatial_partial_contDiff hp i).smul contDiff_const

theorem unitPeriods_sub {V} [Sub V] {f g : Space → V}
    (hf : UnitPeriods f) (hg : UnitPeriods g) : UnitPeriods (f - g) := by
  intro x i
  change f (x + coordinateVector i) - g (x + coordinateVector i) = f x - g x
  rw [hf x i, hg x i]

/-- Squared `L²` distance, using the actual unit-cube Lebesgue integral. -/
noncomputable def energy (u v : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x => ‖(u - v) (t, x)‖ ^ 2)

noncomputable def energyRate (u v : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x => 2 * ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ)

noncomputable def dissipation (w : VelocityField) (t : ℝ) : ℝ :=
  ∑ i, cubeIntegral (fun x => ‖spatialPartial i (fun y => w (t, y)) x‖ ^ 2)

noncomputable def coupling (u w : VelocityField) (t : ℝ) : ℝ :=
  cubeIntegral (fun x => ⟪w (t, x), spatialDerivative u t x (w (t, x))⟫_ℝ)

theorem energy_nonneg u v t : 0 ≤ energy u v t :=
  cubeIntegral_nonneg (fun _ => sq_nonneg _)

theorem dissipation_nonneg w t : 0 ≤ dissipation w t :=
  Finset.sum_nonneg (fun _ _ => cubeIntegral_nonneg (fun _ => sq_nonneg _))

/-- The exact difference-energy balance, derived from the actual PDE,
pressure cancellation, divergence-free transport, and viscous integration
by parts. No energy inequality is an input. -/
theorem energy_balance {u v} {p q} {t}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t, x)))
    (hp : ContDiff ℝ ∞ (fun x => p (t, x)))
    (hq : ContDiff ℝ ∞ (fun x => q (t, x)))
    (hpu : UnitPeriods (fun x => u (t, x)))
    (hpv : UnitPeriods (fun x => v (t, x)))
    (hpp : UnitPeriods (fun x => p (t, x)))
    (hpq : UnitPeriods (fun x => q (t, x)))
    (hdu : ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (htu : ∀ x, DifferentiableAt ℝ (fun s => u (s, x)) t)
    (htv : ∀ x, DifferentiableAt ℝ (fun s => v (s, x)) t)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x) :
    energyRate u v t = -2 * dissipation (u - v) t - 2 * coupling u (u - v) t := by
  have hw : ContDiff ℝ ∞ (fun x => (u - v) (t, x)) := hu.sub hv
  have hpw : UnitPeriods (fun x => (u - v) (t, x)) := unitPeriods_sub hpu hpv
  have hL := (hw.inner ℝ (spatialLaplacian_contDiff hw)).continuous
  have hN := (hw.inner ℝ ((hu.fderiv_right infty_add_one_le).clm_apply hw)).continuous
  have hT := (hw.inner ℝ ((hw.fderiv_right infty_add_one_le).clm_apply hv)).continuous
  unfold energyRate
  rw [cubeIntegral_const_mul, (show (fun x => ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ) =
      (fun x => ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative u t x ((u - v) (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), spatialDerivative (u - v) t x (v (t, x))⟫_ℝ -
        ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) by
      funext x
      rw [difference_equation hu hv hp hq (htu x) (htv x) (hNS x)]
      simp [inner_sub_right])]
  change 2 * cubeIntegral (fun x =>
    ⟪(u - v) (t, x), spatialLaplacian (u - v) t x⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y => u (t, y)) x ((u - v) (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), fderiv ℝ (fun y => (u - v) (t, y)) x (v (t, x))⟫_ℝ -
    ⟪(u - v) (t, x), pressureGradient (p - q) t x⟫_ℝ) = _
  rw [cubeIntegral_sub ((hL.fun_sub hN).fun_sub hT) ((hw.inner ℝ (pressureGradient_contDiff (p := p - q) (t := t) (hp.sub hq))).continuous), cubeIntegral_sub (hL.fun_sub hN) hT,
    cubeIntegral_sub hL hN, (fun {w : VelocityField} {t : ℝ}
      (hw : ContDiff ℝ ∞ (fun x : Space => w (t, x)))
      (hpw : UnitPeriods (fun x : Space => w (t, x))) ↦ show cubeIntegral (fun x => ⟪w (t, x), spatialLaplacian w t x⟫_ℝ) =
        -(∑ i, cubeIntegral (fun x => ‖spatialPartial i (fun y => w (t, y)) x‖ ^ 2)) by
        rw [(show cubeIntegral (fun x => ⟪w (t, x), spatialLaplacian w t x⟫_ℝ) =
            ∑ i, cubeIntegral (fun x =>
              ⟪w (t, x), spatialPartial i (spatialPartial i (fun y => w (t, y))) x⟫_ℝ) by
            simp [spatialLaplacian, inner_sum]
            exact cubeIntegral_sum Finset.univ _ (fun i _ =>
              (hw.inner ℝ (spatial_partial_contDiff (spatial_partial_contDiff hw i) i)).continuous)), ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold spatialPartial
        simpa [spatialPartial, real_inner_self_eq_norm_sq] using
          (fun {f g : Space → Space}
            (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
            (hpf : UnitPeriods f) (hpg : UnitPeriods g) i ↦ show cubeIntegral (fun x => ⟪f x, spatialPartial i g x⟫_ℝ) =
              -cubeIntegral (fun x => ⟪spatialPartial i f x, g x⟫_ℝ) by
              have h := cubeIntegral_partial_eq_zero ((hf.inner ℝ hg).of_le (nat_le_infty 1)) (show UnitPeriods (fun x => ⟪f x, g x⟫_ℝ) by
                  intro x j
                  change ⟪f (x + coordinateVector j), g (x + coordinateVector j)⟫_ℝ = _
                  rw [hpf x j, hpg x j]) i
              rw [(show spatialPartial i (fun x => ⟪f x, g x⟫_ℝ) =
                  (fun x => ⟪f x, spatialPartial i g x⟫_ℝ + ⟪spatialPartial i f x, g x⟫_ℝ) by
                  funext x
                  exact fderiv_inner hf hg x (coordinateVector i))] at h
              dsimp [spatialPartial] at h ⊢
              rw [cubeIntegral_add
                (hf.inner ℝ (spatial_partial_contDiff hg i)).continuous
                ((spatial_partial_contDiff hf i).inner ℝ hg).continuous] at h
              exact eq_neg_of_add_eq_zero_left h) hw (spatial_partial_contDiff hw i) hpw
            ((fun {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
            {f : Space → V} (hf : UnitPeriods f) i ↦ show UnitPeriods (spatialPartial i f) by
                intro x j
                exact congrArg (fun A => A (coordinateVector i)) ((fun {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
                    {f : Space → V} (hp : ∀ x : Space, ∀ i : Fin 3, f (x + coordinateVector i) = f x)
                    x i ↦ show fderiv ℝ f (x + coordinateVector i) = fderiv ℝ f x by
                    rw [← fderiv_comp_add_right (coordinateVector i)]
                    exact congrArg (fun g => fderiv ℝ g x) (funext (hp · i))) hf x j)) hpw i) i) hw hpw,
    (fun {w v : Space → Space}
      (hw : ContDiff ℝ ∞ w) (hv : ContDiff ℝ ∞ v)
      (hpw : UnitPeriods w) (hpv : UnitPeriods v)
      (hA : ∀ x, (∑ i : Fin 3, spatialPartial i v x i) = 0) ↦ show cubeIntegral (fun x => ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) = 0 by
        have h := cubeIntegral_fderiv_apply_zero (hw.norm_sq ℝ) hv ((fun {f : Space → Space} hf ↦ show UnitPeriods (‖f ·‖ ^ 2) by
            intro x i
            exact congrArg (fun v => ‖v‖ ^ 2) (hf x i)) hpw) hpv hA
        rw [(show (fun x => fderiv ℝ (‖w ·‖ ^ 2) x (v x)) =
            (fun x => 2 * ⟪w x, fderiv ℝ w x (v x)⟫_ℝ) by
            funext x
            exact fderiv_normsq hw x (v x)), cubeIntegral_const_mul] at h
        linarith) hw hv hpw hpv hdv,
    (fun {w : VelocityField} {p : PressureField} {t : ℝ}
      (hw : ContDiff ℝ ∞ (fun x : Space => w (t, x)))
      (hp : ContDiff ℝ ∞ (fun x : Space => p (t, x)))
      (hpw : UnitPeriods (fun x : Space => w (t, x)))
      (hpp : UnitPeriods (fun x : Space => p (t, x)))
      (hA : ∀ x, spatialDivergence w t x = 0) ↦ show cubeIntegral (fun x => ⟪w (t, x), pressureGradient p t x⟫_ℝ) = 0 by
        rw [(show (fun x => ⟪w (t, x), pressureGradient p t x⟫_ℝ) =
            (fun x => fderiv ℝ (fun y => p (t, y)) x (w (t, x))) by
            funext x
            exact inner_pressureGradient p t x (w (t, x)))]
        exact cubeIntegral_fderiv_apply_zero hp hw hpp hpw hA) hw (hp.sub hq) hpw (unitPeriods_sub hpp hpq) (show ∀ x, spatialDivergence (u - v) t x = 0 by
            intro x
            rw [spatialDivergence_sub hu hv, hdu x, hdv x, sub_self])]
  simp [sub_zero, dissipation, coupling, spatialDerivative]
  ring

theorem energy_rate_le {u v} {p q} {t B}
    (hu : ContDiff ℝ ∞ (fun x => u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x => v (t, x)))
    (hp : ContDiff ℝ ∞ (fun x => p (t, x)))
    (hq : ContDiff ℝ ∞ (fun x => q (t, x)))
    (hpu : UnitPeriods (fun x => u (t, x)))
    (hpv : UnitPeriods (fun x => v (t, x)))
    (hpp : UnitPeriods (fun x => p (t, x)))
    (hpq : UnitPeriods (fun x => q (t, x)))
    (hdu : ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ x, spatialDivergence v t x = 0)
    (htu : ∀ x, DifferentiableAt ℝ (fun s => u (s, x)) t)
    (htv : ∀ x, DifferentiableAt ℝ (fun s => v (s, x)) t)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hB : ∀ y ∈ cube, ‖spatialDerivative u t (toSpace y)‖ ≤ B) :
    energyRate u v t ≤ (2 * B) * energy u v t := by
  rw [energy_balance hu hv hp hq hpu hpv hpp hpq hdu hdv htu htv hNS]
  have hc : -coupling u (u - v) t ≤ B * energy u v t := by
    have hw : ContDiff ℝ ∞ (fun x => (u - v) (t, x)) := hu.sub hv
    unfold coupling energy
    rw [← cubeIntegral_neg, ← cubeIntegral_const_mul]
    apply cubeIntegral_mono_on_cube
      (hw.inner ℝ ((hu.fderiv_right infty_add_one_le).clm_apply hw)).continuous.neg
      (continuous_const.mul (hw.norm_sq ℝ).continuous)
    intro y hy
    exact nonlinear_energy_bound _ _ (hB y hy)
  have hd := dissipation_nonneg (u - v) t
  linarith

theorem time_differentiable_at_interior {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b t} {u : SpaceTime → V} (hu : ContDiffOn ℝ ∞ u (slab a b))
    (ht : t ∈ Ioo a b) x :
    DifferentiableAt ℝ (fun s => u (s, x)) t :=
  ((smooth_at_interior hu ht x).comp t
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

theorem energy_continuousOn {a b} {u v : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hv : ContDiffOn ℝ ∞ v (slab a b)) :
    ContinuousOn (energy u v) (Icc a b) := cubeIntegral_continuousOn_Icc ((hu.sub hv).norm_sq ℝ : ContDiffOn ℝ ∞ (fun z : SpaceTime => ‖(u - v) z‖ ^ 2)
      (Icc a b ×ˢ univ)).continuousOn

/-- Differentiation under the genuine spatial integral is justified by
joint smoothness and compactness of the cube. -/
theorem energy_hasDerivAt {a b t} {u v : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b)) (hv : ContDiffOn ℝ ∞ v (slab a b))
    (ht : t ∈ Ioo a b) : HasDerivAt (energy u v) (energyRate u v t) t := by
  have hF : ContDiffOn ℝ 1 (fun z => ‖(u - v) z‖ ^ 2)
      (Ioo a b ×ˢ univ) :=
    (((hu.sub hv).norm_sq ℝ).of_le (nat_le_infty 1)).mono
      (fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩)
  have h := hasDerivAt_cubeIntegral_of_contDiffOn isOpen_Ioo hF ht
  have hA : (fun x => deriv (fun s => ‖(u - v) (s, x)‖ ^ 2) t) =
      (fun x => 2 * ⟪(u - v) (t, x), temporalDerivative (u - v) t x⟫_ℝ) := by
    funext x
    exact (energy_density_derivative
      (time_differentiable_at_interior (u := u - v) (hu.sub hv) ht x)).deriv
  rw [hA] at h
  exact h

theorem energy_initial_zero {u v} {a}
    (hinitial : ∀ x, u (a, x) = v (a, x)) : energy u v a = 0 := by
  unfold energy
  rw [(show (fun x => ‖(u - v) (a, x)‖ ^ 2) = (fun _ => (0 : ℝ)) by
      funext x
      simp [Pi.sub_apply, hinitial x, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]), cubeIntegral_zero]

/-- Classical uniqueness on a compact time interval for the exact periodic
Navier--Stokes equation of `ProblemStatement`, with viscosity one. Both
solutions have the same force and initial datum. The energy inequality,
uniform gradient bound, and spatial integration identities are conclusions
of the preceding proofs, not assumptions of this theorem. -/
theorem classical_uniqueness_on_Icc {a b}
    {u v : VelocityField} {p q : PressureField} {f : VelocityField}
    (hu : ContDiffOn ℝ ∞ u (slab a b))
    (hv : ContDiffOn ℝ ∞ v (slab a b))
    (hp : ContDiffOn ℝ ∞ p (slab a b))
    (hq : ContDiffOn ℝ ∞ q (slab a b))
    (hpu : UnitSpatialPeriodsOn (Icc a b) u)
    (hpv : UnitSpatialPeriodsOn (Icc a b) v)
    (hpp : UnitSpatialPeriodsOn (Icc a b) p)
    (hpq : UnitSpatialPeriodsOn (Icc a b) q)
    (hdu : ∀ t ∈ Ioo a b, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo a b, ∀ x, spatialDivergence v t x = 0)
    (hNSu : ∀ t ∈ Ioo a b, ∀ x, navierStokesResidual u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo a b, ∀ x, navierStokesResidual v q t x = f (t, x))
    (hinitial : ∀ x, u (a, x) = v (a, x)) :
    ∀ t ∈ Icc a b, ∀ x, u (t, x) = v (t, x) := by
  by_cases hab : a < b
  · have hD : IsCompact (toSpace '' cube) :=
            (show IsCompact cube from isCompact_Icc).image toSpace.continuous
    obtain ⟨B, _, hB⟩ := exists_gradient_bound hab hu hD
    have hA : ∀ t ∈ Ioo a b, energyRate u v t ≤ (2 * B) * energy u v t := by
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      exact energy_rate_le (spatial_smooth hu ht') (spatial_smooth hv ht')
        (spatial_smooth hp ht') (spatial_smooth hq ht')
        (hpu t ht') (hpv t ht') (hpp t ht') (hpq t ht') (hdu t ht) (hdv t ht)
        (time_differentiable_at_interior hu ht) (time_differentiable_at_interior hv ht)
        (fun x => (hNSu t ht x).trans (hNSv t ht x).symm)
        (fun y hy => hB t ht' (toSpace y) ⟨y, hy, rfl⟩)
    have hC := (fun {a b K : ℝ} {E E' : ℝ → ℝ} (hab : a ≤ b)
      (hG : ContinuousOn E (Icc a b)) (hinitial : E a = 0)
      (hE : ∀ t ∈ Icc a b, 0 ≤ E t)
      (hF : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
      (hA : ∀ t ∈ Ioo a b, E' t ≤ K * E t) ↦ show ∀ t ∈ Icc a b, E t = 0 by
        let G : ℝ → ℝ := fun t => Real.exp (-K * t) * E t
        let G' : ℝ → ℝ := fun t => Real.exp (-K * t) * (E' t - K * E t)
        intro t ht
        have hle := (show AntitoneOn G (Icc a b) by
            apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hG : ContinuousOn G (Icc a b))
            · intro t ht
              exact ((fun t ht ↦ show HasDerivAt G (G' t) t by
                  convert! (((hasDerivAt_id t).const_mul (-K)).exp).mul (hF t ht) using 1
                  dsimp [G, G']
                  ring) t (by simpa [interior_Icc] using ht)).hasDerivWithinAt
            · intro t ht
              exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
                (sub_nonpos.2 (hA t (by simpa [interior_Icc] using ht)))) ⟨le_rfl, hab⟩ ht ht.1
        rw [(show G a = 0 by simp [G, hinitial])] at hle
        exact le_antisymm (show E t ≤ 0 by
            dsimp [G] at hle
            nlinarith [Real.exp_pos (-K * t)]) (hE t ht)) hab.le (energy_continuousOn hu hv)
      (energy_initial_zero hinitial) (fun t _ => energy_nonneg u v t)
      (fun t ht => energy_hasDerivAt hu hv ht) hA
    intro t ht x
    exact (fun {u v : VelocityField} {t : ℝ}
      (hu : Continuous (fun x : Space => u (t, x)))
      (hv : Continuous (fun x : Space => v (t, x)))
      (hpu : UnitPeriods (fun x : Space => u (t, x)))
      (hpv : UnitPeriods (fun x : Space => v (t, x)))
      (hC : energy u v t = 0) x ↦ show u (t, x) = v (t, x) by
        obtain ⟨z, hz, hzx⟩ := exists_cube_representative
          (f := fun z => (u - v) (t, z)) (fun i y => (unitPeriods_sub hpu hpv : UnitPeriods (fun z => (u - v) (t, z))) y i) x
        let y : Coords := toSpace.symm z
        have hcz := (eq_zero_on_cube_of_integral_norm_sq_eq_zero (hu.sub hv) hC) y (show y ∈ cube by
            constructor <;> intro i
            · exact (hz i).1
            · exact (hz i).2)
        rw [(toSpace.apply_symm_apply z : toSpace y = z)] at hcz
        exact sub_eq_zero.1 (hzx.symm.trans hcz)) (spatial_smooth hu ht).continuous (spatial_smooth hv ht).continuous
      (hpu t ht) (hpv t ht) (hC t ht) x
  · intro t ht x
    simpa [(le_antisymm (ht.2.trans (le_of_not_gt hab)) ht.1 : t = a)] using hinitial x

end NavierStokes.PeriodicUniqueness
