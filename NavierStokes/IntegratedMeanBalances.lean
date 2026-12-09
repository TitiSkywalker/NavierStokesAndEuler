module

public import NavierStokes.PressureStream
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import NavierStokes.RadialAlias

@[expose] public section

/-!
# Integrated tangential balances from actual radial differential expressions

All moments below are actual Bochner integrals. Compact radial support supplies
the boundary cancellations, and parameter derivatives pass under integrals by
the dominated differentiation theorem in `TransportPrimitive`.
-/

noncomputable section

namespace NavierStokes.IntegratedMeanBalances

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval

noncomputable def moment (n : ℕ) (f : ℝ → ℝ) : ℝ := ∫ r, r ^ n * f r

theorem weighted_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) n : Integrable (fun r => r ^ n * f r) :=
  ((continuous_id.pow n).mul hf).integrable_of_hasCompactSupport hs.mul_left

theorem moment_add {f g} n
    (hf : Integrable (fun r => r ^ n * f r))
    (hg : Integrable (fun r => r ^ n * g r)) :
    moment n (fun r => f r + g r) = moment n f + moment n g := by simp_all [moment, mul_add, integral_add]

theorem moment_sub {f g} n
    (hf : Integrable (fun r => r ^ n * f r))
    (hg : Integrable (fun r => r ^ n * g r)) :
    moment n (fun r => f r - g r) = moment n f - moment n g := by simp_all [moment, mul_sub, integral_sub]

theorem moment_const_mul n c f :
    moment n (c * f ·) = c * moment n f := by simp [moment, ← mul_assoc, mul_comm _ c, mul_assoc, integral_const_mul, mul_comm]

theorem deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem ae_radial_ne_zero : ∀ᵐ r : ℝ, r ≠ 0 := by simp [Measure.ae_ne]

/-- Weighted integration by parts; compact support supplies both endpoint terms. -/
theorem moment_deriv_succ {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) n :
    moment (n + 1) (deriv f) = -((n + 1 : ℕ) : ℝ) * moment n f := by
  simpa only [moment, Pi.mul_apply, mul_assoc, integral_const_mul, neg_mul] using (integral_mul_deriv_eq_deriv_mul_of_integrable (fun r _ => (show ∀ r, HasDerivAt (fun s => s ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * r ^ n) r by
      intro r
      simpa using (hasDerivAt_id r).fun_pow (n + 1)) r)
      (fun r _ => (hf.differentiable (by simp) r).hasDerivAt)
      (weighted_integrable (deriv_smooth hf).continuous hs.deriv (n + 1))
      (by
        change Integrable (fun r => (((n + 1 : ℕ) : ℝ) * r ^ n) * f r)
        simpa only [mul_assoc] using
          (weighted_integrable hf.continuous hs n).const_mul ((n + 1 : ℕ) : ℝ))
      (weighted_integrable hf.continuous hs (n + 1)))

noncomputable def radialDivergence (c : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f r + c / r * f r

noncomputable def angularRadialViscosity (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / r ^ 2

noncomputable def axialRadialViscosity (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r

theorem weighted_angular_divergence_ae f :
    (fun r => r ^ 2 * radialDivergence 2 f r) =ᵐ[volume]
      (fun r => r ^ 2 * deriv f r + 2 * (r * f r)) := by
  filter_upwards [ae_radial_ne_zero] with r hr
  unfold radialDivergence
  field_simp [hr]

theorem weighted_axial_divergence_ae f :
    (fun r => r * radialDivergence 1 f r) =ᵐ[volume]
      (fun r => r * deriv f r + f r) := by
  filter_upwards [ae_radial_ne_zero] with r hr
  unfold radialDivergence
  field_simp [hr]

theorem angular_divergence_integrable {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r => r ^ 2 * radialDivergence 2 f r) := by
  apply Integrable.congr _ (weighted_angular_divergence_ae f).symm
  have h := (weighted_integrable (deriv_smooth hf).continuous hs.deriv 2).add
    ((weighted_integrable hf.continuous hs 1).const_mul 2)
  simp [pow_one] at h
  exact h

theorem axial_divergence_integrable {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r => r * radialDivergence 1 f r) := by
  apply Integrable.congr _ (weighted_axial_divergence_ae f).symm
  have h := (weighted_integrable (deriv_smooth hf).continuous hs.deriv 1).add
    (hf.continuous.integrable_of_hasCompactSupport hs)
  simp [pow_one] at h
  exact h

theorem moment_angular_divergence {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : moment 2 (radialDivergence 2 f) = 0 := by
  unfold moment
  rw [integral_congr_ae (weighted_angular_divergence_ae f), integral_add (weighted_integrable (deriv_smooth hf).continuous hs.deriv 2) (show Integrable (fun r => 2 * (r * f r)) by simpa [pow_one] using (weighted_integrable hf.continuous hs 1).const_mul 2),
    integral_const_mul]
  have hb := moment_deriv_succ hf hs 1
  norm_num [moment] at hb
  linarith

theorem moment_axial_divergence {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : moment 1 (radialDivergence 1 f) = 0 := by
  simp [moment, pow_one]
  rw [integral_congr_ae (weighted_axial_divergence_ae f), integral_add (by simpa [pow_one] using weighted_integrable (deriv_smooth hf).continuous hs.deriv 1) (hf.continuous.integrable_of_hasCompactSupport hs)]
  have hb := moment_deriv_succ hf hs 0
  norm_num [moment] at hb
  linarith

/-- The radial pressure moment follows from the actual derivative equation. -/
theorem pressure_moment {p g} (hp : ContDiff ℝ ∞ p)
    (hs : HasCompactSupport p) (hd : ∀ r, deriv p r = g r) :
    moment 1 p = -(1 / 2 : ℝ) * moment 2 g := by
  have hb := moment_deriv_succ hp hs 1
  rw [show deriv p = g from funext hd] at hb
  norm_num at hb
  linarith

theorem weighted_angular_viscosity_ae f :
    (fun r => r ^ 2 * angularRadialViscosity f r) =ᵐ[volume]
      (fun r => r ^ 2 * deriv (deriv f) r + r * deriv f r - f r) := by
  filter_upwards [ae_radial_ne_zero] with r hr
  unfold angularRadialViscosity
  field_simp [hr]

theorem weighted_axial_viscosity_ae f :
    (fun r => r * axialRadialViscosity f r) =ᵐ[volume]
      (fun r => r * deriv (deriv f) r + deriv f r) := by
  filter_upwards [ae_radial_ne_zero] with r hr
  unfold axialRadialViscosity
  field_simp [hr]

theorem angular_viscosity_integrable {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r => r ^ 2 * angularRadialViscosity f r) := by
  apply Integrable.congr _ (weighted_angular_viscosity_ae f).symm
  exact ((weighted_integrable (deriv_smooth (deriv_smooth hf)).continuous hs.deriv.deriv 2).add
    (show Integrable (fun r => r * deriv f r) by simpa [pow_one] using weighted_integrable (deriv_smooth hf).continuous hs.deriv 1)).sub (hf.continuous.integrable_of_hasCompactSupport hs)

theorem axial_viscosity_integrable {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Integrable (fun r => r * axialRadialViscosity f r) := by
  apply Integrable.congr _ (weighted_axial_viscosity_ae f).symm
  exact (show Integrable (fun r => r * deriv (deriv f) r) by
      simpa [pow_one] using
        weighted_integrable (deriv_smooth (deriv_smooth hf)).continuous hs.deriv.deriv 1).add ((deriv_smooth hf).continuous.integrable_of_hasCompactSupport hs.deriv)

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem moment_angular_viscosity {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : moment 2 (angularRadialViscosity f) = 0 := by
  have hi2 := weighted_integrable (deriv_smooth (deriv_smooth hf)).continuous hs.deriv.deriv 2
  have hi1 : Integrable (fun r => r * deriv f r) := by
    simpa [pow_one] using weighted_integrable (deriv_smooth hf).continuous hs.deriv 1
  have his : Integrable (fun r => r ^ 2 * deriv (deriv f) r + r * deriv f r) := hi2.add hi1
  unfold moment
  rw [integral_congr_ae (weighted_angular_viscosity_ae f),
    integral_sub his (hf.continuous.integrable_of_hasCompactSupport hs : Integrable f), integral_add hi2 hi1]
  have h2 := moment_deriv_succ (deriv_smooth hf) hs.deriv 1
  have h1 := moment_deriv_succ hf hs 0
  norm_num [moment] at h1 h2
  linarith

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem moment_axial_viscosity {f} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : moment 1 (axialRadialViscosity f) = 0 := by
  have hi1 : Integrable (fun r => r * deriv (deriv f) r) := by
    simpa [pow_one] using
      weighted_integrable (deriv_smooth (deriv_smooth hf)).continuous hs.deriv.deriv 1
  simp [moment, pow_one]
  rw [integral_congr_ae (weighted_axial_viscosity_ae f), integral_add hi1 ((deriv_smooth hf).continuous.integrable_of_hasCompactSupport hs.deriv : Integrable (deriv f))]
  have h1 := moment_deriv_succ (deriv_smooth hf) hs.deriv 0
  norm_num [moment] at h1
  linarith

/-! ## Smooth compact radial families and their moments -/

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def radialMoment (n : ℕ) (F : ℝ × P → ℝ) (p : P) : ℝ :=
  moment n (fun r => F (r, p))

noncomputable def parameterPartial (v : P) (F : ℝ × P → ℝ) (x : ℝ × P) : ℝ :=
  fderiv ℝ F x (0, v)

theorem parameterPartial_smooth v {F : ℝ × P → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (parameterPartial v F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem parameterPartial_supported v {a b} {F : ℝ × P → ℝ}
    (hs : RadialAlias.RadiallySupported a b F) :
    RadialAlias.RadiallySupported a b (parameterPartial v F) :=
  RadialAlias.radialSupport_fderiv_apply hs (0, v)

theorem radial_slice_smooth {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F) p :
    ContDiff ℝ ∞ (fun r => F (r, p)) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem radial_slice_compact {a b} {F : ℝ × P → ℝ}
    (hs : RadialAlias.RadiallySupported a b F) p :
    HasCompactSupport (fun r => F (r, p)) :=
  HasCompactSupport.intro isCompact_Icc (fun r hr => by
    by_contra h
    exact hr (hs h))

omit [NormedSpace ℝ P] in
theorem radialMoment_eq_interval {a b} {F}
    (hF : Continuous F) (hs : RadialAlias.RadiallySupported a b F) n (p : P) :
    radialMoment n F p = ∫ r in a..b, r ^ n * F (r, p) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hc : Continuous (fun r => r ^ n * F (r, p)) :=
    (continuous_id.pow n).mul (hF.comp (continuous_id.prodMk continuous_const))
  exact (show support (fun r => r ^ n * F (r, p)) ⊆ Ioo a b by simpa [interior_Icc] using hc.isOpen_support.subset_interior_iff.2 (show support (fun r => r ^ n * F (r, p)) ⊆ Icc a b by
      intro r hr
      exact hs (right_ne_zero_of_mul hr))).trans Ioo_subset_Ioc_self

theorem parameterIntegral_fderiv_apply {F : P × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    a b p v :
    fderiv ℝ (fun q => ∫ r in a..b, F (q, r)) p v =
      ∫ r in a..b, fderiv ℝ F (p, r) (v, 0) := by
  rw [(TransportPrimitive.parameterIntegral_hasFDerivAt (g := F) hF a b p).fderiv,
    ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact ((TransportPrimitive.parameterDerivative_contDiff hF).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable a b

theorem weighted_swap_smooth {F} (hF : ContDiff ℝ ∞ F) n :
    ContDiff ℝ ∞ (fun x : P × ℝ => x.2 ^ n * F (x.2, x.1)) :=
  (contDiff_snd.pow n).mul (hF.comp (contDiff_snd.prodMk contDiff_fst))

theorem radialMoment_smooth {a b} {F : ℝ × P → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) n :
    ContDiff ℝ ∞ (radialMoment n F) := by
  rw [(funext (radialMoment_eq_interval hF.continuous hs n) : radialMoment n F = (fun p => ∫ r in a..b, r ^ n * F (r, p)))]
  exact TransportPrimitive.parameterIntegral_contDiff
    (g := fun x => x.2 ^ n * F (x.2, x.1)) (weighted_swap_smooth hF n) a b

theorem radialMoment_parameterPartial {a b} {F} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) n (p v : P) :
    fderiv ℝ (radialMoment n F) p v = radialMoment n (parameterPartial v F) p := by
  rw [(funext (radialMoment_eq_interval hF.continuous hs n) : radialMoment n F = (fun q => ∫ r in a..b, r ^ n * F (r, q))), parameterIntegral_fderiv_apply (weighted_swap_smooth hF n),
    radialMoment_eq_interval (parameterPartial_smooth v hF).continuous
      (parameterPartial_supported v hs)]
  apply intervalIntegral.integral_congr
  intro r _
  exact congrArg (fun L => L v) ((TransportPrimitive.parameter_hasFDerivAt
      (g := fun x => x.2 ^ n * F (x.2, x.1))
      (weighted_swap_smooth hF n) p r).unique (show HasFDerivAt (fun q => r ^ n * F (r, q))
        ((r ^ n) • (fderiv ℝ F (r, p)).comp (ContinuousLinearMap.inr ℝ ℝ P)) p by
          exact (((hF.differentiable (by simp)) (r, p)).hasFDerivAt.comp p
            (hasFDerivAt_prodMk_right r p)).const_mul (r ^ n)))

theorem zero_mass_parameterPartial {a b} {F} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) n
    (hm : radialMoment n F = 0) (p v : P) :
    radialMoment n (parameterPartial v F) p = 0 := by
  rw [← radialMoment_parameterPartial hF hs n p v, hm]
  simp

theorem zero_mass_parameterPartial_twice {a b} {F} (hF : ContDiff ℝ ∞ F)
    (hs : RadialAlias.RadiallySupported a b F) n
    (hm : radialMoment n F = 0) (p v w : P) :
    radialMoment n (parameterPartial w (parameterPartial v F)) p = 0 := by
  apply zero_mass_parameterPartial (parameterPartial_smooth v hF)
    (parameterPartial_supported v hs) n _ p w
  funext q
  exact zero_mass_parameterPartial hF hs n hm q v

end Families

/-! ## Actual torus averages annihilate the lift derivatives -/

section Torus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def torusInner (F : (P × ℝ) × ℝ → ℝ) (q : P × ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, F (q, x)

noncomputable def torusAverage (F : (P × ℝ) × ℝ → ℝ) (p : P) : ℝ :=
  ∫ y in (0 : ℝ)..1, torusInner F (p, y)

noncomputable def fixedPartial (v : (P × ℝ) × ℝ) (F : (P × ℝ) × ℝ → ℝ)
    (q : (P × ℝ) × ℝ) : ℝ := fderiv ℝ F q v

noncomputable def slowPartial (v : P) (F : (P × ℝ) × ℝ → ℝ) : (P × ℝ) × ℝ → ℝ :=
  fixedPartial ((v, 0), 0) F

noncomputable def torusPartial (v : ℝ × ℝ) (F : (P × ℝ) × ℝ → ℝ) : (P × ℝ) × ℝ → ℝ :=
  fixedPartial ((0, v.2), v.1) F

structure TorusPeriodic (F : (P × ℝ) × ℝ → ℝ) : Prop where
  first : ∀ q, F (q + ((0, 0), 1)) = F q
  second : ∀ q, F (q + ((0, 1), 0)) = F q

theorem fixedPartial_smooth v {F : (P × ℝ) × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fixedPartial v F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem torusInner_smooth {F : (P × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (torusInner F) :=
  TransportPrimitive.parameterIntegral_contDiff (g := F) hF 0 1

/-- Both parameter-integral interchanges are proved from joint smoothness on
the compact torus coordinate square. -/
theorem torusAverage_fderiv {F} (hF : ContDiff ℝ ∞ F) (p v : P) :
    fderiv ℝ (torusAverage F) p v = torusAverage (slowPartial v F) p := by
  rw [show torusAverage F = (fun p => ∫ y in (0 : ℝ)..1, torusInner F (p, y)) from rfl,
    parameterIntegral_fderiv_apply (torusInner_smooth hF) 0 1 p v]
  apply intervalIntegral.integral_congr
  intro y _
  exact parameterIntegral_fderiv_apply hF 0 1 (p, y) (v, 0)

theorem torusAverage_add {F G}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p : P) :
    torusAverage (fun q => F q + G q) p = torusAverage F p + torusAverage G p := by
  unfold torusAverage
  rw [(show torusInner (fun q => F q + G q) = (fun q => torusInner F q + torusInner G q) by
      funext q
      exact intervalIntegral.integral_add
        ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1))]
  exact intervalIntegral.integral_add
    (((torusInner_smooth hF).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    (((torusInner_smooth hG).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem torusAverage_coeff_mul (a : P → ℝ) F p :
    torusAverage (fun q => a q.1.1 * F q) p = a p * torusAverage F p := by simp [torusAverage, torusInner, intervalIntegral.integral_const_mul]

theorem torusAverage_torusPartial_zero v {F}
    (hF : ContDiff ℝ ∞ F) (hp : TorusPeriodic F) (p : P) :
    torusAverage (torusPartial v F) p = 0 := by
  rw [(fun v (F : (P × ℝ) × ℝ → ℝ) ↦ show torusPartial v F = (fun q => v.1 * fixedPartial ((0, 0), 1) F q +
        v.2 * fixedPartial ((0, 1), 0) F q) by
      funext q
      simp only [torusPartial, fixedPartial, (show (((0 : P), v.2), v.1) =
          v.1 • (((0 : P), 0), (1 : ℝ)) + v.2 • (((0 : P), 1), (0 : ℝ)) by ext <;> simp), map_add, map_smul, smul_eq_mul]),
    torusAverage_add (contDiff_const.mul (fixedPartial_smooth _ hF))
      (contDiff_const.mul (fixedPartial_smooth _ hF))]
  rw [torusAverage_coeff_mul (fun _ => v.1), torusAverage_coeff_mul (fun _ => v.2),
    (fun {F : (P × ℝ) × ℝ → ℝ}
      hF (hp : TorusPeriodic F) p ↦ show torusAverage (fixedPartial ((0, 0), 1) F) p = 0 by
        simp only [torusAverage, (show ∀ y, torusInner (fixedPartial ((0, 0), 1) F) (p, y) = 0 by
            intro y
            have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (show ∀ x, HasDerivAt (fun s => F ((p, y), s))
                (fixedPartial ((0, 0), 1) F ((p, y), x)) x by
                intro x
                exact ((hF.differentiable (by simp)) ((p, y), x)).hasFDerivAt.comp_hasDerivAt x
                  ((hasDerivAt_const x (p, y)).prodMk (hasDerivAt_id x))) x)
              (((fixedPartial_smooth ((0, 0), 1) hF).continuous.comp
                (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
            rw [(show F ((p, y), 1) = F ((p, y), 0) by simpa only [Prod.add_def, add_zero, zero_add] using hp.first ((p, y), 0)), sub_self] at hA
            exact hA), intervalIntegral.integral_zero]) hF hp, (fun {F : (P × ℝ) × ℝ → ℝ}
      hF (hp : TorusPeriodic F) p ↦ show torusAverage (fixedPartial ((0, 1), 0) F) p = 0 by
        simpa only [torusAverage, (show torusInner F (p, 1) = torusInner F (p, 0) by
            apply intervalIntegral.integral_congr
            intro x _
            simpa only [Prod.add_def, add_zero, zero_add] using hp.second ((p, 0), x)), sub_self] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (show ∀ y, HasDerivAt (fun s => torusInner F (p, s))
                (torusInner (fixedPartial ((0, 1), 0) F) (p, y)) y by
                intro y
                have hh := (((torusInner_smooth hF).differentiable (by simp)) (p, y)).hasFDerivAt.comp_hasDerivAt y
                  ((hasDerivAt_const y p).prodMk (hasDerivAt_id y))
                have he := parameterIntegral_fderiv_apply hF 0 1 (p, y) (0, 1)
                change fderiv ℝ (torusInner F) (p, y) (0, 1) =
                  torusInner (fixedPartial ((0, 1), 0) F) (p, y) at he
                rw [he] at hh
                exact hh) y) (((torusInner_smooth (fixedPartial_smooth ((0, 1), 0) hF)).continuous.comp
                (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1 : IntervalIntegrable
                (fun y => torusInner (fixedPartial ((0, 1), 0) F) (p, y)) volume 0 1))) hF hp]
  simp

end Torus

/-! ## The averaged chart balances and their exact weighted integrals -/

theorem weighted_integrable_add {n} {f g : ℝ → ℝ}
    (hf : Integrable (fun r => r ^ n * f r))
    (hg : Integrable (fun r => r ^ n * g r)) :
    Integrable (fun r => r ^ n * (f r + g r)) := by simp_all [mul_add]

theorem weighted_integrable_const_mul {n} {f : ℝ → ℝ}
    (hf : Integrable (fun r => r ^ n * f r)) c :
    Integrable (fun r => r ^ n * (c * f r)) := by simp [mul_left_comm, hf.const_mul]

theorem moment_balance_algebra n α β δ f g h j k l
    (hf : Integrable (fun r => r ^ n * f r))
    (hg : Integrable (fun r => r ^ n * g r))
    (hh : Integrable (fun r => r ^ n * h r))
    (hj : Integrable (fun r => r ^ n * j r))
    (hk : Integrable (fun r => r ^ n * k r))
    (hl : Integrable (fun r => r ^ n * l r)) :
    moment n (fun r => α * f r + g r + β * h r - β * (j r + δ * k r) - l r) =
      α * moment n f + moment n g + β * moment n h -
        β * (moment n j + δ * moment n k) - moment n l := by
  have hα := weighted_integrable_const_mul hf α
  have hβ := weighted_integrable_const_mul hh β
  have hδ := weighted_integrable_const_mul hk δ
  have hB := weighted_integrable_add (weighted_integrable_add hα hg) hβ
  have hA := weighted_integrable_const_mul (weighted_integrable_add hj hδ) β
  rw [moment_sub n ((fun {n : ℕ} {f g : ℝ → ℝ}
      (hf : Integrable (fun r => r ^ n * f r))
      (hg : Integrable (fun r => r ^ n * g r)) ↦ show Integrable (fun r => r ^ n * (f r - g r)) by
      simpa [mul_sub] using (hf.sub hg : Integrable (fun r => r ^ n * f r - r ^ n * g r))) hB hA) hl,
    moment_sub n hB hA, moment_add n (weighted_integrable_add hα hg) hβ,
    moment_add n hα hg, moment_const_mul, moment_const_mul, moment_const_mul,
    moment_add n hj hδ, moment_const_mul]

abbrev MeanParameter := ℝ × ℝ
abbrev MeanPoint := ℝ × MeanParameter
abbrev MeanField := MeanPoint → ℝ

/-- Joint smoothness and a common compact radial shell are genuine input
regularity conditions on the pointwise fields, not conditions on their moments. -/
structure SmoothShell (a b : ℝ) (F : MeanField) : Prop where
  smooth : ContDiff ℝ ∞ F
  supported : RadialAlias.RadiallySupported a b F

/-! ## Restriction to the physical positive radial half-line -/

/-! ## The actual pressure primitive (33), without a supplied derivative identity -/

section PressurePrimitive

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Exact moment of the constructed compact pressure, including its normalized
mean correction. The derivative used in the proof is a theorem of the actual
physical transport integral, not an assumption here. -/
theorem constructed_pressure_moment {d a b M}
    (ha : 0 < a) hab (hd : 0 < d) (v : ℝ × ℝ)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (hper : PressureStream.TorusPeriodicLift f)
    s :
    moment 1 (fun r => PressureStream.torusAverage
      (PressureStream.meanPressure d a b M hab v f) (r, s)) =
      -(1 / 2 : ℝ) * moment 2 (fun r => PressureStream.torusAverage f (r, s)) +
        (moment 2 (PressureStream.rho a b hab) / 2) * PressureStream.pressureMass f s := by
  exact (fun {p g ρ : ℝ → ℝ} P
      (hp : ContDiff ℝ ∞ p) (hsp : HasCompactSupport p)
      (hg : Continuous g) (hsg : HasCompactSupport g)
      (hρ : Continuous ρ) (hsρ : HasCompactSupport ρ)
      (hd : ∀ r, deriv p r = g r - ρ r * P) ↦ show moment 1 p = -(1 / 2 : ℝ) * moment 2 g + (moment 2 ρ / 2) * P by
      rw [pressure_moment hp hsp hd,
        moment_sub 2 (weighted_integrable hg hsg 2)
          (by simpa [mul_assoc] using
            (weighted_integrable hρ hsρ 2).mul_const P), (fun n f c ↦ show moment n (f · * c) = moment n f * c by simp [moment, ← mul_assoc, integral_mul_const])]
      ring) (PressureStream.pressureMass f s)
    (PressureStream.torusAverage_slice_contDiff
      (PressureStream.meanPressure_contDiff ha hab hd v hf hs) s)
    (PressureStream.torusAverage_slice_hasCompactSupport
      (PressureStream.meanPressure_supported ha hab hd v hf hs) s)
    (PressureStream.torusAverage_slice_contDiff hf s).continuous
    (PressureStream.torusAverage_slice_hasCompactSupport hs s)
    (PressureStream.rho_contDiff a b hab).continuous
    (PressureStream.rho_hasCompactSupport a b hab)
    (fun r => (PressureStream.meanPressure_bar_hasDerivAt ha hab hd v hf hs hper s r).deriv)

end PressurePrimitive

end NavierStokes.IntegratedMeanBalances
