module

public import NavierStokes.RadialHeatProfile
public import NavierStokes.OutgoingTail
public import NavierStokes.LeadingStress
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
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
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import NavierStokes.ParametricFlatFactor
open Real

@[expose] public section

/-!
# Terminal heat tails and backward stress

All derivatives and integrals are actual analytic operations. The backward
stress is defined independently of the separate global moment condition that
identifies it with an axis-based stress primitive.
-/

noncomputable section

namespace NavierStokes.TerminalStress

open Set Filter MeasureTheory
open SimilarityProfile (partialT partialS partialZ)
open scoped Topology ContDiff

theorem contDiffAt_deriv {f : ℝ → ℝ} {r} {m n}
    (hf : ContDiffAt ℝ n f r) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (deriv f) r :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- Radial-viscosity terms left after cancelling the heat equation for `K`. -/
noncomputable def viscousResidual (K f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -K r * (deriv (deriv f) r + deriv f r / r) - 2 * deriv K r * deriv f r

noncomputable def boundary (K f : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 2 * K r * deriv f r

noncomputable def correction (K f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r * K r - r ^ 2 * deriv K r) * deriv f r

noncomputable def backwardStress (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ u in Ioi r, u ^ 2 * R u) / r ^ 2

/-- The exact backward integration-by-parts identity. Integrability and the
vanishing boundary at infinity are explicit local-tail hypotheses. -/
theorem integral_viscousResidual {K f} {r} (hr : 0 < r)
    (hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u)
    (hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 f u)
    (hv : IntegrableOn (fun u => u ^ 2 * viscousResidual K f u) (Ioi r))
    (hc : IntegrableOn (correction K f) (Ioi r))
    (hboundary : Tendsto (boundary K f) atTop (𝓝 0)) :
    (∫ u in Ioi r, u ^ 2 * viscousResidual K f u) =
      boundary K f r + ∫ u in Ioi r, correction K f u := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (show ∀ u ∈ Ici r, HasDerivAt (boundary K f)
      (correction K f u - u ^ 2 * viscousResidual K f u) u by
      intro u hu
      exact (fun {K f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
        (hK : DifferentiableAt ℝ K r) (hf : ContDiffAt ℝ 2 f r) ↦ show HasDerivAt (boundary K f)
          (correction K f r - r ^ 2 * viscousResidual K f r) r by
          have hdf := (contDiffAt_deriv hf (m := 1) (by norm_num)).differentiableAt (by norm_num)
          apply ((((hasDerivAt_id r).fun_pow 2).fun_mul hK.hasDerivAt).fun_mul hdf.hasDerivAt).congr_deriv
          simp [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
          unfold correction viscousResidual
          field_simp ; ring) (ne_of_gt (hr.trans_le hu)) (hK u hu) (hf u hu)) (hc.sub hv) hboundary
  rw [integral_sub hc hv] at he
  linarith

theorem backwardStress_formula {K f T : ℝ → ℝ} {r} (hr : 0 < r)
    (hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u)
    (hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 f u)
    (hv : IntegrableOn (fun u => u ^ 2 * viscousResidual K f u) (Ioi r))
    (hc : IntegrableOn (correction K f) (Ioi r))
    (ht : IntegrableOn (fun u => u ^ 2 * T u) (Ioi r))
    (hboundary : Tendsto (boundary K f) atTop (𝓝 0)) :
    backwardStress (fun u => T u + viscousResidual K f u) r =
      K r * deriv f r +
        ((∫ u in Ioi r, u ^ 2 * T u) + ∫ u in Ioi r, correction K f u) / r ^ 2 := by
  unfold backwardStress
  simp_rw [mul_add]
  rw [integral_add ht hv, integral_viscousResidual hr hK hf hv hc hboundary]
  unfold boundary
  field_simp ; ring

theorem correction_nonneg {K f} {r} (hr : 0 ≤ r)
    (hK : 0 ≤ K r) (hKr : deriv K r ≤ 0) (hfr : 0 ≤ deriv f r) :
    0 ≤ correction K f r := by
  apply mul_nonneg _ hfr
  exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hKr).trans
    (mul_nonneg hr hK))

/-- A precise version of the time-integral lower comparison. The extra
coefficient comparison is distinct from mere monotonicity of `K`. -/
theorem backwardStress_ge_mass {K f T : ℝ → ℝ} {r c} (hr : 0 < r)
    (hK : ∀ u ∈ Ici r, DifferentiableAt ℝ K u)
    (hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 f u)
    (hv : IntegrableOn (fun u => u ^ 2 * viscousResidual K f u) (Ioi r))
    (hc : IntegrableOn (correction K f) (Ioi r))
    (ht : IntegrableOn (fun u => u ^ 2 * T u) (Ioi r))
    (hboundary : Tendsto (boundary K f) atTop (𝓝 0))
    (hfi : IntegrableOn (deriv f) (Ioi r)) (hflim : Tendsto f atTop (𝓝 1))
    (hKpos : ∀ u ∈ Ici r, 0 ≤ K u) (hKdec : ∀ u ∈ Ioi r, deriv K u ≤ 0)
    (hfinc : ∀ u ∈ Ici r, 0 ≤ deriv f u)
    (hcompare : ∀ u ∈ Ioi r, c * deriv f u ≤ u ^ 2 * T u) :
    (c / r ^ 2) * (1 - f r) ≤
      backwardStress (fun u => T u + viscousResidual K f u) r := by
  have hA : r ∈ Ici r := by simp
  rw [backwardStress_formula hr hK hf hv hc ht hboundary]
  calc
    _ = c * (1 - f r) / r ^ 2 := by ring
    _ ≤ ((∫ u in Ioi r, u ^ 2 * T u) + ∫ u in Ioi r, correction K f u) / r ^ 2 := (div_le_div_of_nonneg_right ((show c * (1 - f r) ≤ ∫ u in Ioi r, u ^ 2 * T u by
        simpa [integral_const_mul, (integral_Ioi_of_hasDerivAt_of_tendsto'
            (fun u hu => ((hf u hu).differentiableAt (by norm_num)).hasDerivAt) hfi hflim)] using (setIntegral_mono_on (hfi.const_mul c) ht measurableSet_Ioi hcompare)).trans (le_add_of_nonneg_right (show 0 ≤ ∫ u in Ioi r, correction K f u by
        apply setIntegral_nonneg measurableSet_Ioi
        intro u hu
        have hu' : u ∈ Ici r := by grind [le_of_lt]
        exact correction_nonneg (hr.le.trans hu') (hKpos u hu') (hKdec u hu) (hfinc u hu')))) (sq_nonneg r))
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (hKpos r hA) (hfinc r hA) : 0 ≤ K r * deriv f r)

/-- The heat carrier with the manuscript's arbitrary fixed normalization. -/
noncomputable def heatAmplitude (C a t r : ℝ) : ℝ :=
  C * RadialHeatProfile.radialProfile a (1 - t) r

theorem heatAmplitude_pos {C a t r} (hC : 0 < C) (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : 0 < heatAmplitude C a t r := by
  have hτ := sub_pos.2 ht
  unfold heatAmplitude RadialHeatProfile.radialProfile RadialHeatProfile.spatialProfile
  exact mul_pos hC (mul_pos (rpow_pos_of_pos (by positivity) _)
    (RadialHeatProfile.profile_pos ha (by positivity)))

theorem heatAmplitude_deriv_neg {C a t r} (hC : 0 < C) (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : deriv (heatAmplitude C a t) r < 0 := RadialHeatProfile.scaled_radialProfile_derivative_neg hC ha (sub_pos.2 ht) hr

theorem heatAmplitude_heat_equation C {a t r} (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) :
    deriv (heatAmplitude C a · r) t =
      deriv (deriv (heatAmplitude C a t)) r + deriv (heatAmplitude C a t) r / r -
        heatAmplitude C a t r / r ^ 2 := by
  unfold heatAmplitude
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
    RadialHeatProfile.scaled_forward_radial_heat_equation C ha ht hr

theorem deriv_deriv_mul {f g : ℝ → ℝ} {r}
    (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    deriv (deriv (fun u => f u * g u)) r =
      deriv (deriv f) r * g r + 2 * deriv f r * deriv g r + f r * deriv (deriv g) r := ((((((contDiffAt_deriv hf (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.mul (hg.differentiableAt (by norm_num)).hasDerivAt).add ((hf.differentiableAt (by norm_num)).hasDerivAt.mul ((contDiffAt_deriv hg (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt)).congr_of_eventuallyEq (show deriv (fun u => f u * g u) =ᶠ[𝓝 r]
      (fun u => deriv f u * g u + f u * deriv g u) by
      filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with u hfu hgu
      exact deriv_fun_mul (hfu.differentiableAt (by norm_num)) (hgu.differentiableAt (by norm_num)))).deriv).trans (by ring)

theorem heatAmplitude_contDiffAt C {a t r} (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) : ContDiffAt ℝ ∞ (heatAmplitude C a t) r := contDiffAt_const.mul (((RadialHeatProfile.radialProfile_joint_contDiffOn ha).contDiffAt (show {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} ∈ 𝓝 (r, 1 - t) by
      filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hr),
        continuousAt_snd.eventually (Ioi_mem_nhds (sub_pos.2 ht : 0 < 1 - t))] with p hp hq
      exact ⟨hp, hq.le⟩) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => RadialHeatProfile.radialProfile a p.2 p.1)
      (r, 1 - t)).comp (f := fun u : ℝ => (u, 1 - t)) r (contDiffAt_id.prodMk contDiffAt_const) : ContDiffAt ℝ ∞ (fun u => RadialHeatProfile.radialProfile a (1 - t) u) r)

theorem heatAmplitude_time_differentiable C {a t r} (ha : 1 < a)
    (ht : t < 1) (hr : 0 < r) :
    DifferentiableAt ℝ (heatAmplitude C a · r) t := (((RadialHeatProfile.radialProfile_hasDerivAt_time ha (sub_pos.2 ht) hr).comp t
      ((hasDerivAt_id t).const_sub 1)).const_mul C).differentiableAt

abbrev PhysicalPoint := SimilarityProfile.PhysicalPoint
abbrev PhysicalProfile := SimilarityProfile.PhysicalProfile

noncomputable def radiusPoint (t r z : ℝ) : PhysicalPoint := (t, (r ^ 2 / 2, z))

noncomputable def radialSlice (G : PhysicalProfile) (t z : ℝ) (r : ℝ) : ℝ :=
  G (radiusPoint t r z)

theorem radiusPoint_contDiff t z : ContDiff ℝ ∞ (radiusPoint t · z) :=
  contDiff_const.prodMk (((contDiff_id.pow 2).div_const 2).prodMk contDiff_const)

theorem radialSlice_hasDerivAt {G : PhysicalProfile} {t r z}
    (hG : DifferentiableAt ℝ G (radiusPoint t r z)) :
    HasDerivAt (radialSlice G t z) (r * partialS G (radiusPoint t r z)) r := by
  apply (hG.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk
      ((RadialHeatProfile.radiusSquared_hasDerivAt r).prodMk (hasDerivAt_const r z)))).congr_deriv
  rw [show (0, (r, 0)) = r • ((0, (1, 0)) : PhysicalPoint) by ext <;> simp, map_smul]
  rfl

theorem timeSlice_hasDerivAt {G : PhysicalProfile} {p : PhysicalPoint}
    (hG : DifferentiableAt ℝ G p) :
    HasDerivAt (fun t => G (t, p.2)) (partialT G p) p.1 :=
  hG.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem partialS_contDiffAt {G : PhysicalProfile} {p : PhysicalPoint} {m n}
    (hG : ContDiffAt ℝ n G p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialS G) p :=
  (hG.fderiv_right hmn).clm_apply contDiffAt_const

theorem radialSlice_second {G : PhysicalProfile} {t r z}
    (hG : ContDiffAt ℝ 2 G (radiusPoint t r z)) :
    deriv (deriv (radialSlice G t z)) r =
      partialS G (radiusPoint t r z) + r ^ 2 * partialS (partialS G) (radiusPoint t r z) := by
  exact ((((hasDerivAt_id r).mul (radialSlice_hasDerivAt ((partialS_contDiffAt hG (m := 1) (by norm_num)).differentiableAt (by norm_num)))).congr_of_eventuallyEq (show deriv (radialSlice G t z) =ᶠ[𝓝 r]
      (fun u => u * partialS G (radiusPoint t u z)) by
      filter_upwards [((radiusPoint_contDiff t z).continuous.continuousAt.eventually
          (hG.eventually (by norm_num)))] with u hu
      exact (radialSlice_hasDerivAt (hu.differentiableAt (by norm_num))).deriv)).deriv).trans (by simp [id_eq, one_mul, radialSlice]; ring)

/-- The actual cylindrical angular radial Laplacian of `r F`. -/
theorem angular_radial_operator {F : PhysicalProfile} {t r z} (hr : r ≠ 0)
    (hF : ContDiffAt ℝ 2 F (radiusPoint t r z)) :
    deriv (deriv (fun u => u * radialSlice F t z u)) r +
        deriv (fun u => u * radialSlice F t z u) r / r -
        r * radialSlice F t z r / r ^ 2 =
      r * (2 * (radiusPoint t r z).2.1 * partialS (partialS F) (radiusPoint t r z) +
        4 * partialS F (radiusPoint t r z)) := by
  have hFs : ContDiffAt ℝ 2 (radialSlice F t z) r :=
    hF.comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  rw [(deriv_deriv_mul (f := fun u => u) contDiffAt_id hFs), (show deriv (fun u => u * radialSlice F t z u) r =
      radialSlice F t z r + r * deriv (radialSlice F t z) r by
      simpa [one_mul, id_eq] using
        ((hasDerivAt_id r).fun_mul ((hFs.differentiableAt (by norm_num)).hasDerivAt)).deriv), radialSlice_second hF,
    (radialSlice_hasDerivAt (hF.differentiableAt (by norm_num))).deriv]
  simp [deriv_id'', deriv_const, zero_mul]
  unfold radiusPoint
  dsimp
  field_simp [hr] ; ring

/-- The terminal flattening factor is an actual function of logarithmic `X`. -/
noncomputable def flattening (h : ℝ) (f : ℝ → ℝ) (p : PhysicalPoint) : ℝ :=
  f (log (SimilarityProfile.X h p))

theorem flattening_contDiffAt {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) {f}
    (hf : ContDiffAt ℝ 2 f (log (SimilarityProfile.X h p))) :
    ContDiffAt ℝ 2 (flattening h f) p := hf.comp p ((((SimilarityProfile.inner_smoothAt hh hh1 ht).fst : ContDiffAt ℝ ∞ (SimilarityProfile.X h) p).log (div_pos hs (SimilarityProfile.q_pos hh hh1 ht) : 0 < SimilarityProfile.X h p).ne').of_le (WithTop.coe_le_coe.2 le_top))

theorem flattening_radial_hasDerivAt {h t r z} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f}
    (hf : DifferentiableAt ℝ f (log (SimilarityProfile.X h (radiusPoint t r z)))) :
    HasDerivAt (radialSlice (flattening h f) t z)
      (2 * deriv f (log (SimilarityProfile.X h (radiusPoint t r z))) / r) r := by
  have hq := SimilarityProfile.q_pos hh hh1 (p := radiusPoint t r z) ht
  apply (hf.hasDerivAt.comp r ((show HasDerivAt (fun u => SimilarityProfile.X h (radiusPoint t u z))
      (r / SimilarityProfile.q h (radiusPoint t r z)) r by
      simpa [SimilarityProfile.X, SimilarityProfile.q, radiusPoint] using
        (RadialHeatProfile.radiusSquared_hasDerivAt r).div_const
          (SimilarityProfile.q h (radiusPoint t r z))).log (div_pos (by dsimp [radiusPoint]; positivity) hq : 0 < SimilarityProfile.X h (radiusPoint t r z)).ne')).congr_deriv
  rw [(show r / SimilarityProfile.q h (radiusPoint t r z) /
      SimilarityProfile.X h (radiusPoint t r z) = 2 / r by
      change r / SimilarityProfile.q h (radiusPoint t r z) /
        (r ^ 2 / 2 / SimilarityProfile.q h (radiusPoint t r z)) = 2 / r
      field_simp [hr.ne', hq.ne'])]
  ring

/-- The displayed terminal angular residual, before axial viscosity, is an
identity of actual time and radial derivatives of `K f_o`. -/
theorem terminal_radial_residual C {h t r z} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f}
    (hf : ContDiffAt ℝ 2 f (log (SimilarityProfile.X h (radiusPoint t r z)))) :
    deriv (fun u => heatAmplitude C (1 + h) u r * flattening h f (radiusPoint u r z)) t -
      (deriv (deriv (fun u => heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u)) r +
        deriv (fun u => heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u) r / r -
        heatAmplitude C (1 + h) t r * radialSlice (flattening h f) t z r / r ^ 2) =
      heatAmplitude C (1 + h) t r *
        (deriv f (log (SimilarityProfile.X h (radiusPoint t r z))) /
          (SimilarityProfile.q h (radiusPoint t r z) *
            CoordinateAlgebra.L h (SimilarityProfile.eta h (radiusPoint t r z)))) +
        viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r := by
  have hft := (fun {h : ℝ} hh (hh1 : h < 1 / 2)
      {p : PhysicalPoint} (ht : p.1 < 1) hs {f : ℝ → ℝ}
      (hf : DifferentiableAt ℝ f (log (SimilarityProfile.X h p))) ↦ show HasDerivAt (fun t => flattening h f (t, p.2))
        (deriv f (log (SimilarityProfile.X h p)) /
          (SimilarityProfile.q h p * CoordinateAlgebra.L h (SimilarityProfile.eta h p))) p.1 by
      have hA : 0 < SimilarityProfile.X h p := div_pos hs (SimilarityProfile.q_pos hh hh1 ht)
      apply (hf.hasDerivAt.comp p.1
          ((SimilarityProfile.X_hasDerivAt_time hh hh1 ht).log hA.ne')).congr_deriv
      unfold CoordinateAlgebra.xTime
      simp [Prod.eta]
      rw [div_right_comm, div_self hA.ne']
      ring) hh hh1 (p := radiusPoint t r z) ht
    (by dsimp [radiusPoint]; positivity) (hf.differentiableAt (by norm_num))
  have hfr : ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) r :=
    (flattening_contDiffAt hh hh1 (p := radiusPoint t r z) ht
        (by dsimp [radiusPoint]; positivity) hf).comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have he := (fun C {a t r : ℝ} (ha : 1 < a)
      (ht : t < 1) (hr : 0 < r) {f : ℝ → ℝ → ℝ}
      (hft : DifferentiableAt ℝ (f · r) t) (hfr : ContDiffAt ℝ 2 (f t) r) ↦ show deriv (fun u => heatAmplitude C a u r * f u r) t -
        (deriv (deriv (fun u => heatAmplitude C a t u * f t u)) r +
          deriv (fun u => heatAmplitude C a t u * f t u) r / r -
          heatAmplitude C a t r * f t r / r ^ 2) =
        heatAmplitude C a t r * deriv (f · r) t +
          viscousResidual (heatAmplitude C a t) (f t) r by
      have hKr : ContDiffAt ℝ 2 (heatAmplitude C a t) r :=
        (heatAmplitude_contDiffAt C ha ht hr).of_le (WithTop.coe_le_coe.2 le_top)
      rw [deriv_fun_mul (heatAmplitude_time_differentiable C ha ht hr) hft,
        deriv_deriv_mul hKr hfr, deriv_fun_mul (hKr.differentiableAt (by norm_num))
          (hfr.differentiableAt (by norm_num)), heatAmplitude_heat_equation C ha ht hr]
      unfold viscousResidual
      ring) C (f := fun u v => flattening h f (radiusPoint u v z))
    (by linarith : 1 < 1 + h) ht hr hft.differentiableAt hfr
  have hB := hft.deriv
  change deriv (fun u => flattening h f (radiusPoint u r z)) t = _ at hB
  rw [hB] at he
  exact he

/-- The angular heat carrier expressed in the regular coordinate `s`. -/
noncomputable def physicalHeat (C a : ℝ) (p : PhysicalPoint) : ℝ :=
  C * RadialHeatProfile.spatialProfile a (1 - p.1) p.2.1

/-- The regular Cartesian swirl coefficient: the physical angular velocity is `r F`. -/
noncomputable def swirlCoefficient (C h : ℝ) (f : ℝ → ℝ) (p : PhysicalPoint) : ℝ :=
  physicalHeat C (1 + h) p * flattening h f p / sqrt (2 * p.2.1)

theorem physicalHeat_contDiffAt C {a} (ha : 1 < a) {p}
    (ht : p.1 < 1) (hs : 0 < p.2.1) : ContDiffAt ℝ ∞ (physicalHeat C a) p := contDiffAt_const.mul (((RadialHeatProfile.spatialProfile_joint_contDiffOn ha).contDiffAt (show {y : ℝ × ℝ | 0 < y.1 ∧ 0 ≤ y.2} ∈ 𝓝 (p.2.1, 1 - p.1) by
      filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hs),
        continuousAt_snd.eventually (Ioi_mem_nhds (sub_pos.2 ht : 0 < 1 - p.1))] with y hy hq
      exact ⟨hy, hq.le⟩) : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => RadialHeatProfile.spatialProfile a y.2 y.1)
      (p.2.1, 1 - p.1)).comp (f := fun y : PhysicalPoint => (y.2.1, 1 - y.1)) p
      (contDiffAt_snd.fst.prodMk (contDiffAt_const.sub contDiffAt_fst)) : ContDiffAt ℝ ∞ (fun y : PhysicalPoint =>
      RadialHeatProfile.spatialProfile a (1 - y.1) y.2.1) p)

theorem swirlCoefficient_amplitude C h f t z {r} (hr : 0 < r) :
    r * swirlCoefficient C h f (radiusPoint t r z) =
      heatAmplitude C (1 + h) t r * radialSlice (flattening h f) t z r := by
  unfold swirlCoefficient physicalHeat radiusPoint heatAmplitude RadialHeatProfile.radialProfile radialSlice
  dsimp
  rw [(show sqrt (2 * (r ^ 2 / 2)) = r by rw [show 2 * (r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq hr.le])]
  simp [radiusPoint]
  field_simp

noncomputable def leadingResidual (C h : ℝ) (f : ℝ → ℝ) (t r z : ℝ) : ℝ :=
  heatAmplitude C (1 + h) t r *
    (deriv f (log (SimilarityProfile.X h (radiusPoint t r z))) /
      (SimilarityProfile.q h (radiusPoint t r z) *
        CoordinateAlgebra.L h (SimilarityProfile.eta h (radiusPoint t r z)))) +
    viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r

theorem swirlCoefficient_leading_residual C {h t r z}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r) {f}
    (hf : ContDiffAt ℝ 2 f (log (SimilarityProfile.X h (radiusPoint t r z)))) :
    r * (partialT (swirlCoefficient C h f) (radiusPoint t r z) -
      2 * (radiusPoint t r z).2.1 * partialS (partialS (swirlCoefficient C h f)) (radiusPoint t r z) -
        4 * partialS (swirlCoefficient C h f) (radiusPoint t r z)) = leadingResidual C h f t r z := by
  have hF := (fun C {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
      {p : PhysicalPoint} (ht : p.1 < 1) hs {f : ℝ → ℝ}
      (hf : ContDiffAt ℝ 2 f (log (SimilarityProfile.X h p))) ↦ show ContDiffAt ℝ 2 (swirlCoefficient C h f) p by
      exact (((physicalHeat_contDiffAt C (by linarith) ht hs).of_le (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ 2 (physicalHeat C (1 + h)) p).mul (flattening_contDiffAt hh hh1 ht hs hf)).div
        ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt (show 2 * p.2.1 ≠ 0 by positivity))
        (ne_of_gt (sqrt_pos.2 (by positivity)))) C hh hh1 (p := radiusPoint t r z) ht
    (by dsimp [radiusPoint]; positivity) hf
  rw [(fun {F : PhysicalProfile} {t r z : ℝ} (hr : r ≠ 0)
      (hF : ContDiffAt ℝ 2 F (radiusPoint t r z)) ↦ show r * (partialT F (radiusPoint t r z) -
        2 * (radiusPoint t r z).2.1 * partialS (partialS F) (radiusPoint t r z) -
          4 * partialS F (radiusPoint t r z)) =
        deriv (fun u => r * F (radiusPoint u r z)) t -
          (deriv (deriv (fun u => u * radialSlice F t z u)) r +
            deriv (fun u => u * radialSlice F t z u) r / r - r * radialSlice F t z r / r ^ 2) by
      have hA : deriv (fun u => r * F (radiusPoint u r z)) t =
          r * partialT F (radiusPoint t r z) :=
        ((timeSlice_hasDerivAt (hF.differentiableAt (by norm_num))).const_mul r).deriv
      rw [hA, angular_radial_operator hr hF]
      ring) hr.ne' hF]
  have he : (fun u => u * radialSlice (swirlCoefficient C h f) t z u) =ᶠ[𝓝 r]
      (fun u => heatAmplitude C (1 + h) t u * radialSlice (flattening h f) t z u) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact swirlCoefficient_amplitude C h f t z hu
  have hB : r * radialSlice (swirlCoefficient C h f) t z r =
      heatAmplitude C (1 + h) t r * radialSlice (flattening h f) t z r := he.self_of_nhds
  rw [(show (fun u => r * swirlCoefficient C h f (radiusPoint u r z)) =
      (fun u => heatAmplitude C (1 + h) u r * flattening h f (radiusPoint u r z)) by
      funext u
      exact swirlCoefficient_amplitude C h f u z hr), he.deriv.deriv_eq, he.deriv_eq, hB]
  exact terminal_radial_residual C hh hh1 ht hr hf

/-- Canonical pressure, normalized at infinity, in the regular coordinate. -/
noncomputable def canonicalPressure (F : PhysicalProfile) (p : PhysicalPoint) : ℝ :=
  -∫ s in Ioi p.2.1, F (p.1, (s, p.2.2)) ^ 2

theorem neg_tailIntegral_hasDerivAt {g : ℝ → ℝ} {a b} (hab : a < b)
    (hi : IntegrableOn g (Ioi a)) (hc : ContinuousOn g (Ioi a)) :
    HasDerivAt (fun x => -(∫ u in Ioi x, g u)) (g b) b := by
  apply ((intervalIntegral.integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 (hi.mono_set (fun _ h => h.1)) : IntervalIntegrable g volume a b)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi b hab) (hc.continuousAt (Ioi_mem_nhds hab))).sub_const
        (∫ u in Ioi a, g u)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hab] with x hx
  have he := setIntegral_sdiff (measurableSet_Ioi : MeasurableSet (Ioi x)) hi
    (Ioi_subset_Ioi hx.le)
  rw [Ioi_sdiff_Ioi] at he
  rw [intervalIntegral.integral_of_le hx.le]
  linarith

/-- The radial pressure balance is derived from the defining improper integral.
Joint pressure differentiability is a separate analytic regularity hypothesis. -/
theorem canonicalPressure_partialS {F} {p} {a}
    (ha : a < p.2.1)
    (hi : IntegrableOn (fun s => F (p.1, (s, p.2.2)) ^ 2) (Ioi a))
    (hc : ContinuousOn (fun s => F (p.1, (s, p.2.2)) ^ 2) (Ioi a))
    (hp : DifferentiableAt ℝ (canonicalPressure F) p) :
    partialS (canonicalPressure F) p = F p ^ 2 := by
  have hp' := hp.hasFDerivAt.comp_hasDerivAt p.2.1
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  exact hp'.unique (neg_tailIntegral_hasDerivAt ha hi hc)

noncomputable def residualCoefficient (F : PhysicalProfile) (p : PhysicalPoint) : ℝ :=
  partialT F p - 2 * p.2.1 * partialS (partialS F) p - 4 * partialS F p - partialZ (partialZ F) p

/-- The actual Cartesian residual of a purely angular velocity. -/
theorem pureSwirl_navierStokesResidual {F P : PhysicalProfile} {t} {x}
    (hF : ContDiffAt ℝ 2 F (AxisymmetricFields.profilePoint t x))
    (hP : DifferentiableAt ℝ P (AxisymmetricFields.profilePoint t x)) :
    ProblemStatement.navierStokesResidual
      (AxisymmetricResidual.velocity (fun _ => 0) F (fun _ => 0)) (AxisymmetricResidual.pressure P) t x =
      AxisymmetricResidual.pack
        (x 0 * (partialS P (AxisymmetricFields.profilePoint t x) - F (AxisymmetricFields.profilePoint t x) ^ 2) -
          x 1 * residualCoefficient F (AxisymmetricFields.profilePoint t x))
        (x 1 * (partialS P (AxisymmetricFields.profilePoint t x) - F (AxisymmetricFields.profilePoint t x) ^ 2) +
          x 0 * residualCoefficient F (AxisymmetricFields.profilePoint t x))
        (partialZ P (AxisymmetricFields.profilePoint t x)) := by
  rw [LocalAxisymmetricResidual.navierStokesResidual_velocity contDiffAt_const hF contDiffAt_const hP]
  have hS : AxisymmetricFields.partialS = partialS := rfl
  have hA : AxisymmetricFields.partialZ = partialZ := rfl
  have hT : AxisymmetricResidual.partialT = partialT := rfl
  have h0S : partialS (fun _ => 0) = fun _ => 0 := by funext p; simp [partialS]
  have h0Z : partialZ (fun _ => 0) = fun _ => 0 := by funext p; simp [partialZ]
  have h0T : partialT (fun _ => 0) = fun _ => 0 := by funext p; simp [partialT]
  rw [(show AxisymmetricResidual.residualRadial (fun _ => 0) F (fun _ => 0) P
      (AxisymmetricFields.profilePoint t x) =
      partialS P (AxisymmetricFields.profilePoint t x) - F (AxisymmetricFields.profilePoint t x) ^ 2 by
      simp [AxisymmetricResidual.residualRadial, AxisymmetricResidual.advectionRadial,
        AxisymmetricResidual.laplaceWeighted, hS, hA, hT, h0S, h0Z, h0T]
      ring), (show AxisymmetricResidual.residualAngular (fun _ => 0) F (fun _ => 0)
      (AxisymmetricFields.profilePoint t x) = -residualCoefficient F (AxisymmetricFields.profilePoint t x) by
      simp [AxisymmetricResidual.residualAngular, AxisymmetricResidual.advectionAngular,
        AxisymmetricResidual.laplaceWeighted, hS, hA, hT, residualCoefficient]
      ring), (show AxisymmetricResidual.residualAxial (fun _ => 0) (fun _ => 0) P
      (AxisymmetricFields.profilePoint t x) = partialZ P (AxisymmetricFields.profilePoint t x) by
      simp [AxisymmetricResidual.residualAxial, AxisymmetricResidual.advectionAxial,
        AxisymmetricResidual.laplaceScalar, hS, hA, hT, h0S, h0Z, h0T])]
  apply congrArg₂ (fun a b => AxisymmetricResidual.pack a b
    (partialZ P (AxisymmetricFields.profilePoint t x)))
  · ring
  · ring

noncomputable def timeDenominator (h t z : ℝ) : ℝ :=
  SimilarityProfile.q h (t, (0, z)) * CoordinateAlgebra.L h (SimilarityProfile.eta h (t, (0, z)))

noncomputable def timeResidual (C h : ℝ) (f : ℝ → ℝ) (t z r : ℝ) : ℝ :=
  heatAmplitude C (1 + h) t r * deriv f (log (SimilarityProfile.X h (radiusPoint t r z))) /
    timeDenominator h t z

theorem timeDenominator_pos {h t z} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) :
    0 < timeDenominator h t z :=
  mul_pos (SimilarityProfile.q_pos hh hh1 ht) (SimilarityProfile.L_pos hh hh1 ht)

theorem leadingResidual_eq_time_add C h f t r z :
    leadingResidual C h f t r z = timeResidual C h f t z r +
      viscousResidual (heatAmplitude C (1 + h) t) (radialSlice (flattening h f) t z) r := by
  unfold leadingResidual timeResidual timeDenominator radiusPoint
  rw [mul_div_assoc]
  rfl

theorem heatAmplitude_antitoneOn {C a t} (hC : 0 < C) (ha : 1 < a) (ht : t < 1) :
    AntitoneOn (heatAmplitude C a t) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) <;> intro r hr
  · exact (heatAmplitude_contDiffAt C ha ht hr).continuousAt.continuousWithinAt
  · have hr' : 0 < r := by simpa [interior_Ioi, mem_Ioi] using hr
    exact ((heatAmplitude_contDiffAt C ha ht hr').differentiableAt (by simp)).differentiableWithinAt
  · exact (heatAmplitude_deriv_neg hC ha ht (show 0 < r by simpa [interior_Ioi, mem_Ioi] using hr)).le

/-- The actual logarithmic time term is a positive weight times `∂r f_o`. -/
theorem weighted_timeResidual {C h t r z} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f}
    (hf : DifferentiableAt ℝ f (log (SimilarityProfile.X h (radiusPoint t r z)))) :
    r ^ 2 * timeResidual C h f t z r =
      (r ^ 3 * heatAmplitude C (1 + h) t r / (2 * timeDenominator h t z)) *
        deriv (radialSlice (flattening h f) t z) r := by
  rw [(flattening_radial_hasDerivAt hh hh1 ht hr hf).deriv]
  unfold timeResidual
  field_simp [hr.ne', (timeDenominator_pos hh hh1 ht).ne']

/-- On a finite remaining radius interval, positivity and decreasing `K`
give a concrete time-weight comparison for the mass lower bound. -/
theorem timeResidual_lower_comparison {C h t r u R z}
    (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    (hr : 0 < r) (hru : r ≤ u) (huR : u ≤ R) {f}
    (hf : DifferentiableAt ℝ f (log (SimilarityProfile.X h (radiusPoint t u z))))
    (hfpos : 0 ≤ deriv f (log (SimilarityProfile.X h (radiusPoint t u z)))) :
    (r ^ 3 * heatAmplitude C (1 + h) t R / (2 * timeDenominator h t z)) *
        deriv (radialSlice (flattening h f) t z) u ≤ u ^ 2 * timeResidual C h f t z u := by
  have hu : 0 < u := hr.trans_le hru
  have hR : 0 < R := hu.trans_le huR
  rw [weighted_timeResidual hh hh1 ht hu hf]
  apply mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hr.le hru 3 : r ^ 3 ≤ u ^ 3) (heatAmplitude_antitoneOn hC (by linarith : 1 < 1 + h) ht hu hR huR) (heatAmplitude_pos hC (by linarith) ht hR).le
      (pow_nonneg hu.le 3))
    (mul_nonneg (by norm_num) (timeDenominator_pos hh hh1 ht).le))
  rw [(flattening_radial_hasDerivAt hh hh1 ht hu hf).deriv]
  exact div_nonneg (mul_nonneg (by norm_num) hfpos) hu.le

noncomputable def terminalStress (C h : ℝ) (f : ℝ → ℝ) (t z r : ℝ) : ℝ :=
  backwardStress (leadingResidual C h f t · z) r

theorem flattening_radial_contDiffAt {h t r z} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : t < 1) (hr : 0 < r) {f} (hf : ContDiff ℝ 2 f) :
    ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) r := (flattening_contDiffAt hh hh1 (p := radiusPoint t r z) ht
      (by dsimp [radiusPoint]; positivity) hf.contDiffAt).comp r ((radiusPoint_contDiff t z).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))

/-- Backward formula instantiated with the actual heat carrier and actual
logarithmic flattening factor. The integrability and boundary conditions
are ordinary conditions on these functions, not assumed stress identities. -/
theorem terminalStress_formula C {h t r z}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r)
    {f} (hf : ContDiff ℝ 2 f)
    (hv : IntegrableOn (fun u => u ^ 2 * viscousResidual (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z) u) (Ioi r))
    (hc : IntegrableOn (correction (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z)) (Ioi r))
    (hT : IntegrableOn (fun u => u ^ 2 * timeResidual C h f t z u) (Ioi r))
    (hb : Tendsto (boundary (heatAmplitude C (1 + h) t)
      (radialSlice (flattening h f) t z)) atTop (𝓝 0)) :
    terminalStress C h f t z r =
      heatAmplitude C (1 + h) t r * deriv (radialSlice (flattening h f) t z) r +
        ((∫ u in Ioi r, u ^ 2 * timeResidual C h f t z u) +
          ∫ u in Ioi r, correction (heatAmplitude C (1 + h) t)
            (radialSlice (flattening h f) t z) u) / r ^ 2 := by
  unfold terminalStress
  rw [(show (leadingResidual C h f t · z) =
      (fun u => timeResidual C h f t z u + viscousResidual (heatAmplitude C (1 + h) t)
        (radialSlice (flattening h f) t z) u) by
      funext u
      exact leadingResidual_eq_time_add C h f t u z)]
  exact backwardStress_formula hr (show ∀ u ∈ Ici r, DifferentiableAt ℝ (heatAmplitude C (1 + h) t) u by
      intro u hu
      exact (heatAmplitude_contDiffAt C (by linarith) ht (hr.trans_le hu)).differentiableAt (by simp)) (fun u hu => flattening_radial_contDiffAt hh hh1 ht (hr.trans_le hu) hf : ∀ u ∈ Ici r, ContDiffAt ℝ 2 (radialSlice (flattening h f) t z) u) hv hc hT hb

/-- A plateau at infinity automatically removes the radial boundary term,
irrespective of the behavior of the heat carrier there. -/
theorem deriv_eventually_zero_of_eventually_const {g : ℝ → ℝ} {c}
    (hg : g =ᶠ[atTop] fun _ => c) : deriv g =ᶠ[atTop] fun _ => 0 := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_gt_atTop R] with u hu
  rw [(show g =ᶠ[𝓝 u] fun _ => c by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact hR v hv.le).deriv_eq, deriv_const]

theorem boundary_tendsto_zero_of_plateau K {g} {c}
    (hg : g =ᶠ[atTop] fun _ => c) : Tendsto (boundary K g) atTop (𝓝 0) := by
  exact tendsto_const_nhds.congr' (show boundary K g =ᶠ[atTop] fun _ => 0 by
      filter_upwards [(deriv_eventually_zero_of_eventually_const hg)] with u hu
      simp [boundary, hu, mul_zero]).symm

theorem logX_radial_tendsto {h t z} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) :
    Tendsto (fun r => log (SimilarityProfile.X h (radiusPoint t r z))) atTop atTop := by
  simpa [SimilarityProfile.X, SimilarityProfile.q, radiusPoint, Function.comp_def] using tendsto_log_atTop.comp (Tendsto.atTop_div_const (SimilarityProfile.q_pos hh hh1 (p := (t, (0, z))) ht)
      (Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) (tendsto_pow_atTop (by norm_num) : Tendsto (fun r => r ^ 2) atTop atTop)))

theorem radial_flattening_plateau {h t z c} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
    {f} (hf : f =ᶠ[atTop] fun _ => c) :
    radialSlice (flattening h f) t z =ᶠ[atTop] fun _ => c :=
  (logX_radial_tendsto (z := z) hh hh1 ht).eventually hf

/-- In particular, the actual outgoing taper gives the zero boundary at infinity. -/
theorem outgoing_boundary_tendsto_zero d C y₀
    {t z} (ht : t < 1) :
    Tendsto (boundary (heatAmplitude C (1 + d.h) t)
      (radialSlice (flattening d.h (fun y => OutgoingTail.tailShape d (y - y₀))) t z)) atTop (𝓝 0) := by
  apply boundary_tendsto_zero_of_plateau
  apply radial_flattening_plateau d.h_pos d.h_lt_half ht
  filter_upwards [eventually_ge_atTop (y₀ + 3)] with y hy
  exact OutgoingTail.tailShape_late d (by linarith)

/-! ## The actual terminal taper and its Gaussian edge -/

theorem edge_half δ : FlatCutoff.edge 1 (δ / 2) = FlatCutoff.edge 4 δ := by
  by_cases hδ : 0 < δ
  · grind [FlatCutoff.edge_of_pos 4 hδ, FlatCutoff.edge_of_pos]
  · grind [FlatCutoff.edge_of_nonpos 4 (le_of_not_gt hδ), FlatCutoff.edge_of_nonpos, div_nonpos_of_nonpos_of_nonneg, le_of_not_gt]

noncomputable def taperDenominator (δ : ℝ) : ℝ :=
  FlatCutoff.edge 1 (1 - δ / 2) + FlatCutoff.edge 4 δ

theorem taperDenominator_pos δ : 0 < taperDenominator δ := by
  simpa [(show 1 - (1 - δ / 2) = δ / 2 by ring), edge_half, taperDenominator] using
    OutgoingSchedule.sigma_denom_pos (1 - δ / 2)

theorem taperDenominator_contDiff : ContDiff ℝ ∞ taperDenominator :=
  ((FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 1)).comp
    (contDiff_const.sub (contDiff_id.div_const 2))).add
      (FlatCutoff.edge_contDiff (by norm_num : (0 : ℝ) < 4))

noncomputable def taperFactor (δ : ℝ) : ℝ := (taperDenominator δ)⁻¹

theorem taperFactor_contDiff : ContDiff ℝ ∞ taperFactor :=
  taperDenominator_contDiff.inv (fun δ => (taperDenominator_pos δ).ne')

theorem taperFactor_pos δ : 0 < taperFactor δ := inv_pos.2 (taperDenominator_pos δ)

/-- The actual outgoing taper has the precise `exp(-4/δ²)` deficit. -/
theorem tailShape_deficit d δ :
    1 - OutgoingTail.tailShape d (3 - δ) = d.rho * FlatCutoff.edge 4 δ * taperFactor δ := by
  unfold OutgoingTail.tailShape OutgoingSchedule.sigma
  rw [(show ((3 - δ) - 1) / 2 = 1 - δ / 2 by ring), (show 1 - (1 - δ / 2) = δ / 2 by ring), edge_half]
  change _ = d.rho * FlatCutoff.edge 4 δ * (taperDenominator δ)⁻¹
  change 1 - (1 - d.rho + d.rho *
    (FlatCutoff.edge 1 (1 - δ / 2) / taperDenominator δ)) = _
  field_simp [(taperDenominator_pos δ).ne']
  unfold taperDenominator
  ring_nf

noncomputable def taperSlopeFactor (d : OutgoingTail.TailData) (δ : ℝ) : ℝ :=
  d.rho * (8 * taperFactor δ + δ ^ 3 * deriv taperFactor δ)

theorem taperSlopeFactor_contDiff d : ContDiff ℝ ∞ (taperSlopeFactor d) := contDiff_const.mul ((contDiff_const.mul taperFactor_contDiff).add
    ((contDiff_id.pow 3).mul (contDiff_infty_iff_deriv.1 taperFactor_contDiff).2))

theorem taperSlopeFactor_zero_pos d : 0 < taperSlopeFactor d 0 := by simp [taperSlopeFactor, zero_mul, add_zero, zero_pow, mul_pos, d.rho_pos, taperFactor_pos]

/-- The actual taper derivative has a smooth positive limiting coefficient
after division by the edge factor `exp(-4/δ²) δ⁻³`. -/
theorem tailShapeDeriv_factorization d δ :
    OutgoingTail.tailShapeDeriv d (3 - δ) =
      (FlatCutoff.edge 4 δ / δ ^ 3) * taperSlopeFactor d δ := by
  have hL : HasDerivAt (fun u => 1 - OutgoingTail.tailShape d (3 - u))
      (OutgoingTail.tailShapeDeriv d (3 - δ)) δ := by
    simpa [Function.comp_apply, mul_neg_one, neg_neg] using
      (((OutgoingTail.tailShape_hasDerivAt d (3 - δ)).comp δ
        ((hasDerivAt_id δ).const_sub 3)).const_sub 1)
  rw [(show (fun u => 1 - OutgoingTail.tailShape d (3 - u)) =
      (fun u => d.rho * (FlatCutoff.edge 4 u * taperFactor u)) by
      funext u
      rw [tailShape_deficit]
      ring)] at hL
  rw [hL.unique (((FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 4) δ).mul
      ((taperFactor_contDiff.differentiable (by simp) δ).hasDerivAt)).const_mul d.rho)]
  unfold taperSlopeFactor
  by_cases hδ : δ = 0
  · subst δ
    simp
  · field_simp [hδ]
    ring

section ParametricEdge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end ParametricEdge

end NavierStokes.TerminalStress
