module

public import NavierStokes.FourierAlias
public import NavierStokes.RadialPullback
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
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
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import NavierStokes.RadialAlias
open ContinuousLinearMap

@[expose] public section

/-!
# Pressure and divergence reconstruction with the exact compactification error

The radial primitives are the actual transport integrals. Slow parameters are
retained separately from the two auxiliary torus coordinates. The pressure
correction uses a constructed smooth bump of integral one.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

namespace NavierStokes.PressureStream
open scoped Topology ContDiff Interval

open TransportPrimitive

abbrev Plane := ℝ × ℝ
abbrev Lift (S : Type) := ℝ × (S × Plane)

/-- A concrete bump strictly inside the radial interval. -/
noncomputable def meanBump (a b : ℝ) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 8
  rOut := (b - a) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- The actual radial density has integral one, with no normalization premise. -/
noncomputable def rho (a b : ℝ) (hab : a < b) : ℝ → ℝ :=
  (meanBump a b hab).normed volume

theorem rho_contDiff a b hab : ContDiff ℝ ∞ (rho a b hab) :=
  (meanBump a b hab).contDiff_normed

theorem rho_integral a b hab : (∫ r, rho a b hab r) = 1 :=
  (meanBump a b hab).integral_normed

theorem rho_support a b hab : support (rho a b hab) ⊆ Icc a b := by
  intro r hr
  rw [rho, ContDiffBump.support_normed_eq] at hr
  change dist r ((a + b) / 2) < (b - a) / 4 at hr
  rw [Real.dist_eq, abs_lt] at hr
  constructor <;> linarith [hr.1, hr.2]

theorem rho_hasCompactSupport a b hab :
    HasCompactSupport (rho a b hab) :=
  (meanBump a b hab).hasCompactSupport_normed

section Average

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def torusInner (f : Lift S → ℝ) (p : (ℝ × S) × ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f (p.1.1, (p.1.2, (x, p.2)))

/-- The bar averages only the auxiliary torus, preserving every slow parameter. -/
noncomputable def torusAverage (f : Lift S → ℝ) (p : ℝ × S) : ℝ :=
  ∫ y in (0 : ℝ)..1, torusInner f (p, y)

theorem torusInner_contDiff {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (torusInner f) := by
  let g : (((ℝ × S) × ℝ) × ℝ) → ℝ := fun q =>
    f (q.1.1.1, (q.1.1.2, (q.2, q.1.2)))
  exact parameterIntegral_contDiff (hf.comp ((contDiff_fst.fst.fst).prodMk
      ((contDiff_fst.fst.snd).prodMk (contDiff_snd.prodMk contDiff_fst.snd))) : ContDiff ℝ ∞ g) 0 1

theorem torusAverage_contDiff {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (torusAverage f) :=
  parameterIntegral_contDiff (torusInner_contDiff hf) 0 1

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem torusAverage_zero_of_forall {f} {p : ℝ × S}
    (hzero : ∀ Y, f (p.1, (p.2, Y)) = 0) : torusAverage f p = 0 := by
  simp [torusAverage, torusInner, hzero]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem torusAverage_supported {a b} {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (torusAverage f) := by
  intro p hp
  by_contra hn
  apply hp
  apply torusAverage_zero_of_forall
  intro Y
  by_contra hne
  exact hn (hs hne)

theorem torusAverage_sub_slow {f} (hf : ContDiff ℝ ∞ f)
    (g : ℝ × S → ℝ) p :
    torusAverage (fun q => f q - g (q.1, q.2.1)) p = torusAverage f p - g p := by
  have hx (y : ℝ) : IntervalIntegrable (fun x => f (p.1, (p.2, (x, y)))) volume 0 1 :=
    (hf.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable 0 1
  have hy : IntervalIntegrable (fun y => torusInner f (p, y)) volume 0 1 :=
    ((torusInner_contDiff hf).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  unfold torusAverage
  simp_rw [(fun y ↦ show torusInner (fun q => f q - g (q.1, q.2.1)) (p, y) =
      torusInner f (p, y) - g p by
      change (∫ x in (0 : ℝ)..1, f (p.1, (p.2, (x, y))) - g p) = _
      rw [intervalIntegral.integral_sub (hx y) intervalIntegrable_const]
      simp [torusInner, intervalIntegral.integral_const, sub_zero, one_smul])]
  rw [intervalIntegral.integral_sub hy intervalIntegrable_const]
  simp

noncomputable def pressureMass (f : Lift S → ℝ) (s : S) : ℝ :=
  ∫ r, torusAverage f (r, s)

theorem torusAverage_slice_integrable {a b} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) s :
    Integrable (fun r => torusAverage f (r, s)) := by
  apply ((torusAverage_contDiff hf).continuous.comp
    (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun r hr => torusAverage_supported hs hr)

theorem pressureMass_eq_interval {a b} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) s :
    pressureMass f s = ∫ r in a..b, torusAverage f (r, s) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hA : Continuous (fun r => torusAverage f (r, s)) :=
    (torusAverage_contDiff hf).continuous.comp (continuous_id.prodMk continuous_const)
  exact (show support (fun r => torusAverage f (r, s)) ⊆ Ioo a b by
      simpa [interior_Icc] using hA.isOpen_support.subset_interior_iff.2
        (show support (fun r => torusAverage f (r, s)) ⊆ Icc a b from
          fun r hr => torusAverage_supported hs hr)).trans Ioo_subset_Ioc_self

theorem pressureMass_contDiff {a b} {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (pressureMass f) := by
  rw [(funext (pressureMass_eq_interval hf hs) : pressureMass f = fun s => ∫ r in a..b, torusAverage f (r, s))]
  exact parameterIntegral_contDiff
    ((torusAverage_contDiff hf).comp (contDiff_snd.prodMk contDiff_fst)) a b

noncomputable def pressureSource (a b : ℝ) (hab : a < b) (f : Lift S → ℝ)
    (p : Lift S) : ℝ := f p - rho a b hab p.1 * pressureMass f p.2.1

theorem pressureSource_contDiff {a b} hab {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (pressureSource a b hab f) :=
  hf.sub (((rho_contDiff a b hab).comp contDiff_fst).mul
    ((pressureMass_contDiff hf hs).comp contDiff_snd.fst))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_supported {a b} hab {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (pressureSource a b hab f) := by
  intro p hp
  by_contra hn
  exact hp (by simp [pressureSource, (show f p = 0 by by_contra hne; exact hn (hs hne)), (show rho a b hab p.1 = 0 by by_contra hne; exact hn (rho_support a b hab hne))])

theorem torusAverage_pressureSource {a b} hab {f}
    (hf : ContDiff ℝ ∞ f) (p : ℝ × S) :
    torusAverage (pressureSource a b hab f) p =
      torusAverage f p - rho a b hab p.1 * pressureMass f p.2 :=
  torusAverage_sub_slow hf (fun q => rho a b hab q.1 * pressureMass f q.2) p

/-- The corrected pressure source has zero integrated torus mean, derived
from the integral-one bump rather than imposed as a hypothesis. -/
theorem pressureSource_mass_zero {a b} hab {f : Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) s :
    pressureMass (pressureSource a b hab f) s = 0 := by
  unfold pressureMass
  simp_rw [torusAverage_pressureSource hab hf]
  have rho_integrable : Integrable (rho a b hab) := (meanBump a b hab).integrable_normed
  rw [integral_sub (torusAverage_slice_integrable hf hs s)
    ((rho_integrable).mul_const _), integral_mul_const, rho_integral, one_mul]
  simp [pressureMass]

end Average

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def radialVector (k : ℝ → ℝ) (v : E) (p : ℝ × E) : ℝ × E :=
  (1, k p.1 • v)

/-- The exact radial graph derivative. The directions are fixed; only its
radial speed is allowed to vary with the slow radius. -/
noncomputable def graphDr (k : ℝ → ℝ) (v : E) (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ f p (radialVector k v p)

/-- A fixed axial graph direction may include both slow and torus directions. -/
noncomputable def graphDz (w : E) (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ f p (0, w)

theorem radialVector_hasFDerivAt {k} v {p}
    (hk : DifferentiableAt ℝ k p.1) :
    HasFDerivAt (radialVector k v)
      ((0 : (ℝ × E) →L[ℝ] ℝ).prod
        (((fderiv ℝ k p.1).comp (fst ℝ ℝ E)).smulRight v)) p := (hasFDerivAt_const (1 : ℝ) p).prodMk
    ((hk.hasFDerivAt.comp p hasFDerivAt_fst).smul_const v)

theorem radialVector_cross_derivative {k} v w {p : ℝ × E}
    (hk : DifferentiableAt ℝ k p.1) :
    fderiv ℝ (radialVector k v) p (0, w) = 0 := by
  rw [(radialVector_hasFDerivAt v hk).fderiv]
  simp

/-- Exact commutation is proved from symmetry of the second derivative and
the vanishing cross derivative of the radial vector field. -/
theorem graphDr_graphDz_comm {f} {k} v w
    {p : ℝ × E} (hf : ContDiffAt ℝ 2 f p) (hk : DifferentiableAt ℝ k p.1) :
    graphDr k v (graphDz w f) p = graphDz w (graphDr k v f) p := by
  have hDF := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (fderiv ℝ f · (0, w)) p (radialVector k v p) =
    fderiv ℝ (fun q => fderiv ℝ f q (radialVector k v q)) p (0, w)
  rw [fderiv_clm_apply hDF (differentiableAt_const _), fderiv_clm_apply hDF ((radialVector_hasFDerivAt v hk).differentiableAt)]
  simp [_root_.add_apply, ContinuousLinearMap.comp_apply,
    flip_apply, radialVector_cross_derivative v w hk,
    fderiv_fun_const, map_zero, zero_add]
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (radialVector k v p) (0, w)

noncomputable def divideRadius (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ := f p / p.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem divideRadius_supported {a b} {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (divideRadius f) := by
  intro p hp
  apply hs
  intro hf
  exact hp (by simp [divideRadius, hf])

/-- Division by radius is harmless for a smooth field supported away from the axis. -/
theorem divideRadius_contDiff {a b} (ha : 0 < a) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (divideRadius f) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hp : p.1 = 0
  · have hz : divideRadius f =ᶠ[𝓝 p] fun _ => 0 := by
      have hA : ∀ᶠ q in 𝓝 p, q.1 < a :=
        continuousAt_fst.eventually (Iio_mem_nhds (by simpa [hp] using ha))
      filter_upwards [hA] with q hq
      simp [divideRadius, radial_zero_of_lt hs hq]
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact hf.contDiffAt.div contDiffAt_fst hp

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem divideRadius_hasFDerivAt {f} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    HasFDerivAt (divideRadius f)
      (f p • ((-(p.1 ^ 2)⁻¹) • (fst ℝ ℝ E)) +
        p.1⁻¹ • fderiv ℝ f p) p := by
  have hi : HasFDerivAt (fun q => q.1⁻¹)
      ((-(p.1 ^ 2)⁻¹) • fst ℝ ℝ E) p :=
    (hasDerivAt_inv hr).comp_hasFDerivAt p hasFDerivAt_fst
  unfold divideRadius
  simpa [div_eq_mul_inv] using hf.hasFDerivAt.fun_mul hi

theorem graphDz_divideRadius {f} w {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    graphDz w (divideRadius f) p = graphDz w f p / p.1 := by
  unfold graphDz
  rw [(divideRadius_hasFDerivAt hf hr).fderiv]
  simp [div_eq_mul_inv, mul_comm]

theorem graphDr_divideRadius {f} k v {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) (hr : p.1 ≠ 0) :
    graphDr k v (divideRadius f) p + divideRadius f p / p.1 = graphDr k v f p / p.1 := by
  unfold graphDr
  rw [(divideRadius_hasFDerivAt hf hr).fderiv]
  unfold divideRadius
  simp [_root_.add_apply,
    _root_.smul_apply, coe_fst', smul_eq_mul, radialVector]
  field_simp ; ring

noncomputable def streamBeta (w : E) (Ψ : ℝ × E → ℝ) : ℝ × E → ℝ :=
  fun p => -graphDz w Ψ p

noncomputable def streamGamma (k : ℝ → ℝ) (v : E) (Ψ : ℝ × E → ℝ) : ℝ × E → ℝ :=
  fun p => graphDr k v Ψ p + divideRadius Ψ p

noncomputable def graphDivergence (k : ℝ → ℝ) (v w : E)
    (β γ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  graphDr k v β p + β p / p.1 + graphDz w γ p

/-- The cylindrical divergence of the actual stream realization is exactly zero. -/
theorem stream_divergence_zero {Ψ} {k} v w
    {p : ℝ × E} (hΨ : ContDiffAt ℝ 2 Ψ p) (hk : DifferentiableAt ℝ k p.1)
    (hr : p.1 ≠ 0) :
    graphDivergence k v w (streamBeta w Ψ) (streamGamma k v Ψ) p = 0 := by
  have hDΨ := (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hΨ' := hΨ.differentiableAt (by norm_num)
  have hZ : DifferentiableAt ℝ (graphDz w Ψ) p := hDΨ.clm_apply (differentiableAt_const _)
  have hR : DifferentiableAt ℝ (graphDr k v Ψ) p :=
    hDΨ.clm_apply (radialVector_hasFDerivAt v hk).differentiableAt
  unfold graphDivergence streamBeta streamGamma
  rw [(fun {f : ℝ × E → ℝ} {k : ℝ → ℝ} {p : ℝ × E}
   (hf : DifferentiableAt ℝ f p) ↦ show graphDr k v (-f ·) p = -graphDr k v f p by simp [graphDr, hf.hasFDerivAt.fun_neg.fderiv, _root_.neg_apply]) hZ, (fun {f g : ℝ × E → ℝ} {p : ℝ × E}
   (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) ↦ show graphDz w (fun q => f q + g q) p = graphDz w f p + graphDz w g p by simp [graphDz, fderiv_fun_add hf hg, _root_.add_apply]) hR ((divideRadius_hasFDerivAt hΨ' hr).differentiableAt : DifferentiableAt ℝ (divideRadius Ψ) p), graphDz_divideRadius w hΨ' hr,
    graphDr_graphDz_comm v w hΨ hk]
  ring

theorem graphDr_supported {a b} {f}
    (hs : RadialAlias.RadiallySupported a b f) k (v : E) :
    RadialAlias.RadiallySupported a b (graphDr k v f) := by
  intro p hp
  apply radialSupport_fderiv hs
  intro hd
  exact hp (by simp [graphDr, hd])

theorem graphDr_contDiff_of_support {a b} (ha : 0 < a)
    {f} {k} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hk : ∀ r, r ≠ 0 → ContDiffAt ℝ ∞ k r) (v : E) :
    ContDiff ℝ ∞ (graphDr k v f) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  by_cases hp : p.1 = 0
  · have hz : graphDr k v f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(continuousAt_fst.eventually (Iio_mem_nhds (by simpa [hp] using ha)) : ∀ᶠ q in 𝓝 p, q.1 < a)] with q hq
      exact radial_zero_of_lt (graphDr_supported hs k v) hq
    exact contDiffAt_const.congr_of_eventuallyEq hz
  · exact (hf.fderiv_right (by simp)).contDiffAt.clm_apply
      (contDiffAt_const.prodMk (((hk p.1 hp).comp p contDiffAt_fst).smul contDiffAt_const))

noncomputable def physicalSpeed (d M r : ℝ) : ℝ := RadialPullback.radialJacobian d r * M

theorem physicalSpeed_smooth d M {r} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (physicalSpeed d M) r :=
  (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr)).mul contDiffAt_const

theorem graphDr_eq_physical d M v f (p : ℝ × E) :
    graphDr (physicalSpeed d M) v f p = RadialPullback.physicalGraphDeriv d M v f p := rfl

end Graph

section Pressure

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Formula (33), with the exact physical shifted primitive. -/
noncomputable def meanPressure (d a b M : ℝ) (hab : a < b) (v : Plane)
    (f : Lift S → ℝ) : Lift S → ℝ :=
  RadialPullback.physicalCompact d a b M (0, v) (pressureSource a b hab f)

noncomputable def pressureAlias (d a b M : ℝ) (hab : a < b) (v : Plane)
    (f : Lift S → ℝ) : Lift S → ℝ :=
  RadialPullback.physicalAlias d a b M (0, v) (pressureSource a b hab f)

theorem meanPressure_contDiff {d a b M} (ha : 0 < a) hab (hd : 0 < d)
    v {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (meanPressure d a b M hab v f) :=
  RadialPullback.physicalCompact_contDiff ha hab hd
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v)

theorem meanPressure_supported {d a b M} (ha : 0 < a) hab (hd : 0 < d)
    v {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (meanPressure d a b M hab v f) :=
  RadialPullback.physicalCompact_supported ha hab hd
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v)

end Pressure

section Stream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def weightedSource (γd : ℝ × E → ℝ) (p : ℝ × E) : ℝ := p.1 * γd p

theorem weightedSource_contDiff {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd) :
    ContDiff ℝ ∞ (weightedSource γd) := contDiff_fst.mul hγ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem weightedSource_supported {a b} {γd : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b γd) :
    RadialAlias.RadiallySupported a b (weightedSource γd) := by
  intro p hp
  apply hs
  intro hγ
  exact hp (by simp [weightedSource, hγ])

/-- The actual physical stream `r⁻¹ Ic(r γd)`. -/
noncomputable def streamPotential (d a b M : ℝ) (v : E) (γd : ℝ × E → ℝ) : ℝ × E → ℝ :=
  divideRadius (RadialPullback.physicalCompact d a b M v (weightedSource γd))

theorem streamPotential_contDiff {d a b M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    v {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    ContDiff ℝ ∞ (streamPotential d a b M v γd) :=
  divideRadius_contDiff ha
    (RadialPullback.physicalCompact_contDiff ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)
    (RadialPullback.physicalCompact_supported ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)

theorem streamPotential_supported {d a b M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    v {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    RadialAlias.RadiallySupported a b (streamPotential d a b M v γd) :=
  divideRadius_supported
    (RadialPullback.physicalCompact_supported ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v)

theorem streamGamma_contDiff {d a b M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    v {γd : ℝ × E → ℝ} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) :
    ContDiff ℝ ∞ (streamGamma (physicalSpeed d M) v (streamPotential d a b M v γd)) := by
  have hΨ := streamPotential_contDiff (M := M) ha hab hd v hγ hs
  have hΨs := streamPotential_supported (M := M) ha hab hd v hγ hs
  exact (graphDr_contDiff_of_support ha hΨ hΨs (fun _ hr => physicalSpeed_smooth d M hr) v).add
    (divideRadius_contDiff ha hΨ hΨs)

/-- The constructed axial increment is the desired field minus the exact
compactification defect divided by radius. -/
theorem streamGamma_eq_desired_sub_alias {d a b M} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) v {γd} (hγ : ContDiff ℝ ∞ γd)
    (hs : RadialAlias.RadiallySupported a b γd) (p : ℝ × E) (hp : a ≤ p.1) :
    streamGamma (physicalSpeed d M) v (streamPotential d a b M v γd) p =
      γd p - RadialPullback.physicalAlias d a b M v (weightedSource γd) p / p.1 := by
  have hr : p.1 ≠ 0 := (ha.trans_le hp).ne'
  change graphDr (physicalSpeed d M) v (divideRadius _) p + divideRadius (divideRadius _) p = _
  rw [show divideRadius (divideRadius (RadialPullback.physicalCompact d a b M v
      (weightedSource γd))) p =
      divideRadius (RadialPullback.physicalCompact d a b M v (weightedSource γd)) p / p.1 from rfl]
  rw [graphDr_divideRadius _ _ ((RadialPullback.physicalCompact_contDiff ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v).differentiable (by simp) p) hr, graphDr_eq_physical,
    RadialPullback.physicalGraphDeriv_physicalCompact ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M v p hp]
  unfold weightedSource
  field_simp

end Stream

section BarIdentities

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def TorusPeriodicLift (f : Lift S → ℝ) : Prop :=
  ∀ r, ∀ s, FourierAlias.TorusPeriodic (fun Y => f (r, (s, Y)))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem torusAverage_congr_slice {f g} (p : ℝ × S)
    (h : ∀ Y, f (p.1, (p.2, Y)) = g (p.1, (p.2, Y))) :
    torusAverage f p = torusAverage g p := by
  unfold torusAverage torusInner
  apply intervalIntegral.integral_congr
  intro y _
  apply intervalIntegral.integral_congr
  intro x _
  exact h (x, y)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem torusAverage_weightedSource (f : Lift S → ℝ) p :
    torusAverage (weightedSource f) p = p.1 * torusAverage f p :=
  FourierAlias.torusMean_smul p.1 (fun Y => f (p.1, (p.2, Y)))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_periodic {a b} hab {f : Lift S → ℝ}
    (hp : TorusPeriodicLift f) : TorusPeriodicLift (pressureSource a b hab f) := by
  intro r s Y k
  dsimp [pressureSource]
  have he := hp r s Y k
  dsimp at he
  rw [he]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem weightedSource_periodic {f : Lift S → ℝ} (hp : TorusPeriodicLift f) :
    TorusPeriodicLift (weightedSource f) := by
  intro r s Y k
  dsimp [weightedSource]
  have he := hp r s Y k
  dsimp at he
  rw [he]

omit [NormedSpace ℝ S] in
/-- Fubini and translation invariance give the mean of a genuinely shifted
physical radial integral, retaining all slow parameters. -/
theorem torusMean_shifted_integral {a b} (hab : a ≤ b)
    {f} (hf : Continuous f) (hp : TorusPeriodicLift f)
    {φ : ℝ → ℝ} (hφ : Continuous φ) v (s : S) :
    FourierAlias.torusMean (fun Y => ∫ r in a..b, f (r, (s, Y + φ r • v))) =
      ∫ r in a..b, torusAverage f (r, s) := by
  have hg : Continuous (fun q : ℝ × Plane => f (q.1, (s, q.2 + φ q.1 • v))) :=
    hf.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_snd.add ((hφ.comp continuous_fst).smul continuous_const))))
  rw [FourierAlias.torusMean_intervalIntegral hg hab]
  apply intervalIntegral.integral_congr
  intro r _
  exact FourierAlias.torusMean_translate (hp r s) (φ r • v)

theorem meanPressure_bar_eq_integral {d a b M}
    (ha : 0 < a) hab (hd : 0 < d) v
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) p :
    torusAverage (meanPressure d a b M hab v f) p =
      ∫ r in a..p.1, torusAverage f (r, p.2) - rho a b hab r * pressureMass f p.2 := by
  rw [meanPressure, (fun {d a b M : ℝ}
      (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
      {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
      (hp : TorusPeriodicLift f) p (hm : pressureMass f p.2 = 0) ↦ show torusAverage (RadialPullback.physicalCompact d a b M (0, v) f) p =
        ∫ r in a..p.1, torusAverage f (r, p.2) by
      by_cases hr : a ≤ p.1
      · rw [(fun {d a b M : ℝ}
          (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
          {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
          (hp : TorusPeriodicLift f) p (hr : a ≤ p.1) ↦ show torusAverage (RadialPullback.physicalCompact d a b M (0, v) f) p =
            (∫ r in a..p.1, torusAverage f (r, p.2)) -
              interiorCutoff (a ^ d) (b ^ d) (p.1 ^ d) * pressureMass f p.2 by
          let φ : ℝ → ℝ := fun r => M * (r ^ d - p.1 ^ d)
          have hφ : Continuous φ :=
            continuous_const.fun_mul ((Real.continuous_rpow_const hd.le).fun_sub continuous_const)
          have hg : Continuous (fun q : Plane × ℝ => f (q.2, (p.2, q.1 + φ q.2 • v))) :=
            hf.continuous.comp (continuous_snd.prodMk (continuous_const.prodMk
              (continuous_fst.add ((hφ.comp continuous_snd).smul continuous_const))))
          let A : Plane → ℝ := fun Y => ∫ r in a..p.1, f (r, (p.2, Y + φ r • v))
          let B : Plane → ℝ := fun Y => ∫ r in a..b, f (r, (p.2, Y + φ r • v))
          let C : ℝ := interiorCutoff (a ^ d) (b ^ d) (p.1 ^ d)
          change FourierAlias.torusMean (fun Y => RadialPullback.physicalCompact d a b M ((0 : S), v) f
            (p.1, (p.2, Y))) = _
          rw [(show (fun Y => RadialPullback.physicalCompact d a b M ((0 : S), v) f
              (p.1, (p.2, Y))) = fun Y => A Y - C • B Y by
              funext Y
              simpa [A, B, C, Prod.add_def, Prod.smul_def] using
                RadialPullback.physicalCompact_eq_radialIntegral ha hab hd hf hs M ((0 : S), v)
                  (p.1, (p.2, Y)) hr), FourierAlias.torusMean_sub (FourierAlias.continuous_parameter_interval hg hr : Continuous A) (continuous_const.fun_smul (FourierAlias.continuous_parameter_interval hg hab.le : Continuous B)), FourierAlias.torusMean_smul]
          change FourierAlias.torusMean A - C * FourierAlias.torusMean B = _
          rw [torusMean_shifted_integral hr hf.continuous hp hφ v p.2,
            torusMean_shifted_integral hab.le hf.continuous hp hφ v p.2,
            ← pressureMass_eq_interval hf hs p.2]) ha hab hd v hf hs hp p hr, hm, mul_zero, sub_zero]
      · have hlt : p.1 < a := lt_of_not_ge hr
        rw [(torusAverage_zero_of_forall fun Y =>
            radial_zero_of_lt (RadialPullback.physicalCompact_supported ha hab hd hf hs M ((0 : S), v)) hlt : torusAverage (RadialPullback.physicalCompact d a b M ((0 : S), v) f) p = 0)]
        symm
        rw [intervalIntegral.integral_congr (show EqOn (fun r => torusAverage f (r, p.2)) (fun _ => 0) (uIcc a p.1) by
            intro r hr'
            rw [uIcc_of_ge hlt.le] at hr'
            exact radial_zero_of_le (torusAverage_contDiff hf).continuous (torusAverage_supported hs) hr'.2), intervalIntegral.integral_zero]) ha hab hd v
    (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs)
    (pressureSource_periodic hab hp) p (pressureSource_mass_zero hab hf hs p.2)]
  apply intervalIntegral.integral_congr
  intro r _
  exact torusAverage_pressureSource hab hf (r, p.2)

/-- The derivative of the actual mean pressure, needed for weighted moment
integration. It is derived from the integral reconstruction. -/
theorem meanPressure_bar_hasDerivAt {d a b M}
    (ha : 0 < a) hab (hd : 0 < d) v
    {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hp : TorusPeriodicLift f) s r :
    HasDerivAt (fun R => torusAverage (meanPressure d a b M hab v f) (R, s))
      (torusAverage f (r, s) - rho a b hab r * pressureMass f s) r := by
  rw [(funext (fun R => meanPressure_bar_eq_integral ha hab hd v hf hs hp (R, s)) : (fun R => torusAverage (meanPressure d a b M hab v f) (R, s)) =
      fun R => ∫ t in a..R, torusAverage f (t, s) - rho a b hab t * pressureMass f s)]
  exact ((((torusAverage_contDiff hf).continuous.comp (continuous_id.prodMk continuous_const)).sub
      ((rho_contDiff a b hab).continuous.mul continuous_const) : Continuous (fun t => torusAverage f (t, s) - rho a b hab t * pressureMass f s)).integral_hasStrictDerivAt a r).hasDerivAt

end BarIdentities

section GlobalStream

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem streamGamma_eq_desired_sub_alias_global {d a b M}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    {γd} (hγ : ContDiff ℝ ∞ γd) (hs : RadialAlias.RadiallySupported a b γd)
    (p : ℝ × E) :
    streamGamma (physicalSpeed d M) v (streamPotential d a b M v γd) p =
      γd p - RadialPullback.physicalAlias d a b M v (weightedSource γd) p / p.1 := by
  by_cases hp : a ≤ p.1
  · exact streamGamma_eq_desired_sub_alias ha hab hd v hγ hs p hp
  · have hpa : p.1 < a := lt_of_not_ge hp
    have hΨs := streamPotential_supported (M := M) ha hab hd v hγ hs
    rw [radial_zero_of_lt ((fun {a b : ℝ} {Ψ : ℝ × E → ℝ}
   hs k ↦ show RadialAlias.RadiallySupported a b (streamGamma k v Ψ) by
        intro p hp
        by_contra hn
        exact hp (by simp [streamGamma, (show graphDr k v Ψ p = 0 by
            by_contra hne
            exact hn (graphDr_supported hs k v hne)), (show divideRadius Ψ p = 0 by
            by_contra hne
            exact hn (divideRadius_supported hs hne))])) hΨs (physicalSpeed d M)) hpa,
      radial_zero_of_lt hs hpa,
      radial_zero_of_lt (RadialPullback.physicalAlias_supported ha hab hd M v (weightedSource γd)) hpa]
    simp

/-- The total physical radial integral, written in normalized transport coordinates. -/
noncomputable def physicalTotal (d a M : ℝ) (v : E) (g : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  totalIntegral M v (RadialPullback.normalizeSource d a g)
    (RadialPullback.liftChart (RadialPullback.powerChart d a) p)

theorem physicalTotal_eq_integral {d a b M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    v {g} (hg : ContDiff ℝ ∞ g) (hs : RadialAlias.RadiallySupported a b g)
    (p : ℝ × E) (hp : a ≤ p.1) :
    physicalTotal d a M v g p =
      ∫ r in a..b, g (r, p.2 + (M * (r ^ d - p.1 ^ d)) • v) := by
  unfold physicalTotal RadialPullback.liftChart
  rw [RadialPullback.powerChart_eq ha (by linarith) d,
    totalIntegral_eq_radialInterval (RadialPullback.normalizeSource_contDiff ha hd hg).continuous
      (RadialPullback.normalizeSource_supported ha hab hd hs),
    RadialPullback.normalized_radial_integral ha hd hab.le hg]

end GlobalStream

section FinalBar

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem meanPressure_radial_residual_global {d a b M} (ha : 0 < a) hab
    (hd : 0 < d) v {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (p : Lift S) :
    graphDr (physicalSpeed d M) (0, v) (meanPressure d a b M hab v f) p - f p =
      -rho a b hab p.1 * pressureMass f p.2.1 - pressureAlias d a b M hab v f p := by
  rw [graphDr_eq_physical, meanPressure,
    RadialPullback.physicalGraphDeriv_physicalCompact_global ha hab hd
      (pressureSource_contDiff hab hf hs) (pressureSource_supported hab hs) M (0, v) p]
  unfold pressureAlias pressureSource
  ring

omit [NormedSpace ℝ S] in
theorem torusAverage_sub {f g} (hf : Continuous f) (hg : Continuous g)
    (p : ℝ × S) : torusAverage (fun q => f q - g q) p = torusAverage f p - torusAverage g p := by
  change FourierAlias.torusMean (fun Y => f (p.1, (p.2, Y)) - g (p.1, (p.2, Y))) =
    FourierAlias.torusMean (fun Y => f (p.1, (p.2, Y))) -
      FourierAlias.torusMean (fun Y => g (p.1, (p.2, Y)))
  exact FourierAlias.torusMean_sub
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    (hg.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem torusAverage_slice_contDiff {f} (hf : ContDiff ℝ ∞ f) (s : S) :
    ContDiff ℝ ∞ (fun r => torusAverage f (r, s)) :=
  (torusAverage_contDiff hf).comp (contDiff_id.prodMk contDiff_const)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem torusAverage_slice_hasCompactSupport {a b} {f : Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) s :
    HasCompactSupport (fun r => torusAverage f (r, s)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hr => torusAverage_supported hs hr)

/-- Zero weighted bar mass yields precisely the prescribed axial bar, although
the full axial field includes the nonzero compactification alias. -/
theorem streamGamma_bar_eq_desired {d a b M}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    {γd : Lift S → ℝ} (hγ : ContDiff ℝ ∞ γd) (hs : RadialAlias.RadiallySupported a b γd)
    (hp : TorusPeriodicLift γd)
    (hm : ∀ s, (∫ r, r * torusAverage γd (r, s)) = 0) p :
    torusAverage (streamGamma (physicalSpeed d M) (0, v)
      (streamPotential d a b M (0, v) γd)) p = torusAverage γd p := by
  rw [(funext (streamGamma_eq_desired_sub_alias_global ha hab hd (0, v) hγ hs) : streamGamma (physicalSpeed d M) (0, v) (streamPotential d a b M (0, v) γd) =
      fun q => γd q - divideRadius (RadialPullback.physicalAlias d a b M (0, v)
        (weightedSource γd)) q), torusAverage_sub hγ.continuous (divideRadius_contDiff ha (RadialPullback.physicalAlias_contDiff ha hab hd (weightedSource_contDiff hγ)
      (weightedSource_supported hs) M ((0 : S), v)) (RadialPullback.physicalAlias_supported ha hab hd M ((0 : S), v) (weightedSource γd))).continuous,
    (fun f p ↦ show torusAverage (divideRadius f) p = torusAverage f p / p.1 by
        change FourierAlias.torusMean (fun Y => f (p.1, (p.2, Y)) / p.1) =
          FourierAlias.torusMean (fun Y => f (p.1, (p.2, Y))) / p.1
        simpa [smul_eq_mul, mul_comm, div_eq_mul_inv] using
          FourierAlias.torusMean_smul p.1⁻¹ (fun Y => f (p.1, (p.2, Y)))), (fun {d a b M : ℝ}
      (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
      {f : Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
      (hp : TorusPeriodicLift f) p ↦ show torusAverage (RadialPullback.physicalAlias d a b M (0, v) f) p =
        (RadialPullback.radialJacobian d p.1 *
          deriv (interiorCutoff (a ^ d) (b ^ d)) (RadialPullback.powerChart d a p.1)) *
            pressureMass f p.2 by
        let U := RadialPullback.powerChart d a p.1
        let C := RadialPullback.radialJacobian d p.1 * deriv (interiorCutoff (a ^ d) (b ^ d)) U
        change FourierAlias.torusMean (fun Y => C •
          totalIntegral M ((0 : S), v) (RadialPullback.normalizeSource d a f) (U, (p.2, Y))) = _
        rw [FourierAlias.torusMean_smul]
        rw [(show (fun Y => totalIntegral M ((0 : S), v)
            (RadialPullback.normalizeSource d a f) (U, (p.2, Y))) =
            (fun Y => ∫ r in a..b, f (r, (p.2, Y + (M * (r ^ d - U)) • v))) by
            funext Y
            rw [totalIntegral_eq_radialInterval
              (RadialPullback.normalizeSource_contDiff ha hd hf).continuous
              (RadialPullback.normalizeSource_supported ha hab hd hs),
              RadialPullback.normalized_radial_integral ha hd hab.le hf M U ((0 : S), v) (p.2, Y)]
            simp [Prod.smul_def]), torusMean_shifted_integral hab.le hf.continuous hp
          (continuous_const.fun_mul ((Real.continuous_rpow_const hd.le).fun_sub continuous_const)) v p.2,
          ← pressureMass_eq_interval hf hs p.2]
        rfl) ha hab hd v
      (weightedSource_contDiff hγ) (weightedSource_supported hs) (weightedSource_periodic hp)]
  rw [(show pressureMass (weightedSource γd) p.2 = 0 by
      unfold pressureMass
      simp_rw [torusAverage_weightedSource]
      exact hm p.2), mul_zero, zero_div, sub_zero]

end FinalBar

end NavierStokes.PressureStream
