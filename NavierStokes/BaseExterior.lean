module

public import NavierStokes.AssembledSlowBase
public import NavierStokes.BaseResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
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
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import NavierStokes.HeatProfileExtension
public import NavierStokes.PhysicalHeatCoordinates
public import NavierStokes.TerminalPressure
open Real

@[expose] public section

/-!
# The actual pure-heat exterior of the summed slow base

The exterior comparison is with the physical radial heat solution and its
canonical improper-integral pressure. All stream cutoffs are retained until
their coefficients are shown to vanish in an exterior neighborhood.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BaseExterior
open scoped Topology ContDiff BigOperators

open SimilarityProfile ProblemStatement SlowBorelBase

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

section PureHeat

/-- The regular Cartesian swirl coefficient of the physical heat solution. -/
noncomputable def heatCoefficient (C h : ℝ) : PhysicalProfile :=
  TerminalStress.swirlCoefficient C h (fun _ => 1)

/-- The pressure is the literal canonical radial integral. -/
noncomputable def heatPressure (C h : ℝ) : PhysicalProfile :=
  TerminalStress.canonicalPressure (heatCoefficient C h)

noncomputable def heatVelocity (C h : ℝ) : VelocityField :=
  AxisymmetricResidual.velocity (fun _ => 0) (heatCoefficient C h) (fun _ => 0)

noncomputable def heatPressureField (C h : ℝ) : PressureField :=
  AxisymmetricResidual.pressure (heatPressure C h)

theorem heatCoefficient_eq C h p :
    heatCoefficient C h p = TerminalStress.physicalHeat C (1 + h) p / sqrt (2 * p.2.1) := by
  simp [heatCoefficient, TerminalStress.swirlCoefficient, TerminalStress.flattening]

theorem heatCoefficient_z_invariant C h t s z z' :
    heatCoefficient C h (t, (s, z)) = heatCoefficient C h (t, (s, z')) := rfl

theorem heatPressure_z_invariant C h t s z z' :
    heatPressure C h (t, (s, z)) = heatPressure C h (t, (s, z')) := rfl

theorem heatCoefficient_smoothAt C {h} (hh : 0 < h)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (heatCoefficient C h) p := by
  rw [(funext (heatCoefficient_eq C h) : heatCoefficient C h = fun p =>
      TerminalStress.physicalHeat C (1 + h) p / sqrt (2 * p.2.1))]
  exact (TerminalStress.physicalHeat_contDiffAt C (by linarith) ht hs).div
    ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity))
    (ne_of_gt (sqrt_pos.2 (by positivity)))

theorem heatPressure_smoothAt C {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (heatPressure C h) p :=
  TerminalPressure.canonicalPressure_contDiffAt (Y := 0) C hh hh1 ht hs contDiff_const
    (fun _ => by norm_num) (fun _ _ => rfl)

theorem partialZ_of_invariant {f : PhysicalProfile} {p}
    (hf : DifferentiableAt ℝ f p)
    (he : ∀ z, f (p.1, (p.2.1, z)) = f p) : partialZ f p = 0 := by
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2.2
      ((hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))).unique (show HasDerivAt (fun z => f (p.1, (p.2.1, z))) 0 p.2.2 by simpa [he] using hasDerivAt_const p.2.2 (f p))

theorem heatCoefficient_partialZ C {h} (hh : 0 < h)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialZ (heatCoefficient C h) p = 0 :=
  partialZ_of_invariant ((heatCoefficient_smoothAt C hh ht hs).differentiableAt (by simp))
    (heatCoefficient_z_invariant C h _ _ · _)

theorem heatCoefficient_partialZZ C {h} (hh : 0 < h)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialZ (partialZ (heatCoefficient C h)) p = 0 := by
  simp [partialZ, (show partialZ (heatCoefficient C h) =ᶠ[𝓝 p] (fun _ => 0) by
      filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht),
        continuousAt_snd.fst.eventually (Ioi_mem_nhds hs)] with y hyt hys
      exact heatCoefficient_partialZ C hh hyt hys).fderiv_eq]

theorem heatPressure_partialZ C {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialZ (heatPressure C h) p = 0 :=
  partialZ_of_invariant ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp))
    (heatPressure_z_invariant C h _ _ · _)

theorem heatCoefficient_sq_integrable C {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {t a z} (ht : t < 1) (ha : 0 < a) :
    IntegrableOn (fun s => heatCoefficient C h (t, (s, z)) ^ 2) (Ioi a) :=
  TerminalPressure.swirlCoefficient_sq_integrable (p := (t, (a, z))) C hh hh1 ht ha
    continuous_const (fun _ => by norm_num)

theorem heatCoefficient_sq_continuous C {h} (hh : 0 < h)
    {t a z} (ht : t < 1) (ha : 0 < a) :
    ContinuousOn (fun s => heatCoefficient C h (t, (s, z)) ^ 2) (Ioi a) := by
  intro s hs
  exact (((heatCoefficient_smoothAt C hh (p := (t, (s, z))) ht (ha.trans hs)).comp s
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).pow 2).continuousAt.continuousWithinAt

theorem heatPressure_partialS C {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialS (heatPressure C h) p = heatCoefficient C h p ^ 2 :=
  TerminalStress.canonicalPressure_partialS (a := p.2.1 / 2) (by linarith)
    (heatCoefficient_sq_integrable C hh hh1 ht (by positivity))
    (heatCoefficient_sq_continuous C hh ht (by positivity))
    ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp))

theorem heatCoefficient_residual_zero C {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    TerminalStress.residualCoefficient (heatCoefficient C h) p = 0 := by
  let r := sqrt (2 * p.2.1)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hd := TerminalStress.swirlCoefficient_leading_residual C (z := p.2.2) hh hh1 ht hr
    (f := fun _ => 1) contDiffAt_const
  rw [(show TerminalStress.radiusPoint p.1 r p.2.2 = p by
      have hr2 : r ^ 2 = 2 * p.2.1 := sq_sqrt (by positivity)
      simp only [TerminalStress.radiusPoint, hr2]
      congr 1
      ext <;> simp)] at hd
  rw [(show TerminalStress.leadingResidual C h (fun _ => 1) p.1 r p.2.2 = 0 by
      have hc : TerminalStress.radialSlice (TerminalStress.flattening h (fun _ => 1)) p.1 p.2.2 =
          (fun _ => 1) := rfl
      simp [TerminalStress.leadingResidual, TerminalStress.viscousResidual,
        hc])] at hd
  unfold TerminalStress.residualCoefficient
  rw [heatCoefficient_partialZZ C hh ht hs, sub_zero]
  exact ((mul_eq_zero.1 hd).resolve_left hr.ne')

end PureHeat

section ExteriorSummation

/-- Original scalar coefficient and mass identities. These say nothing
about the summed velocity or its residual. -/
structure ExteriorCoefficients (d : Coefficients) (R : ℝ) : Prop where
  axial : ∀ n, ∀ w, R < w.1 → w.2 ∈ Icc (-1) 1 → d.axial n w = 0
  mass : ∀ n, ∀ w : Inner, R < w.1 → w.2 ∈ Icc (-1) 1 →
    ProfileHistories.primitive (d.axial n) w = 0
  phi : ∀ n, 0 < n → ∀ w, R < w.1 → w.2 ∈ Icc (-1) 1 → d.phi n w = 0
  pressure : ∀ n, 0 < n → ∀ w, R < w.1 → w.2 ∈ Icc (-1) 1 → d.pressure n w = 0

theorem ExteriorCoefficients.average {d} {R}
    (hd : ExteriorCoefficients d R) (hR : 0 ≤ R) n {w : Inner}
    (hw : R < w.1) (he : w.2 ∈ Icc (-1) 1) : ProfileHistories.average (d.axial n) w = 0 := by
  have hm := hd.mass n w hw he
  rw [ProfileHistories.primitive_eq_mul_average] at hm
  exact (mul_eq_zero.1 hm).resolve_left (ne_of_gt (hR.trans_lt hw))

theorem physical_eta_mem {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) : (physicalChart h p).2.2 ∈ Icc (-1) 1 :=
  (physicalChart_inner_mem (lo := (physicalChart h p).2.1) (hi := (physicalChart h p).2.1)
    hh hh1 ht ⟨le_rfl, le_rfl⟩).2

noncomputable def exteriorDomain (h R : ℝ) : Set PhysicalPoint :=
  {p | p.1 < 1 ∧ R < (physicalChart h p).2.1}

noncomputable def cartesianExterior (h R : ℝ) : Set SpaceTime :=
  {z | z.1 < 1 ∧ R < (cartesianChart h z).2.1}

theorem exteriorDomain_isOpen {h} (hh : 0 < h) (hh1 : h < 1 / 2) R :
    IsOpen (exteriorDomain h R) := by
  simpa [exteriorDomain, physicalDomain] using
    isOpen_physicalDomain hh hh1
      ((isOpen_Ioi : IsOpen (Ioi R)).prod (isOpen_univ : IsOpen (univ : Set ℝ)))

theorem cartesianExterior_isOpen {h} (hh : 0 < h) (hh1 : h < 1 / 2) R :
    IsOpen (cartesianExterior h R) :=
  (exteriorDomain_isOpen hh hh1 R).preimage
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous

theorem physicalProfile_eq_leading {a} {h b} {f}
    {p : PhysicalPoint} (hf : ∀ n, 0 < n → f n (physicalChart h p).2 = 0) :
    physicalProfile a h b f p = pullback h b (f 0) p := by
  unfold physicalProfile
  rw [show slowSum a h f (physicalChart h p) = f 0 (physicalChart h p).2 from
    BaseResidual.slowSum_eq_leading_of_positive_zero a h _ hf]
  rfl

theorem exterior_stream_zero {a} {h C R} {d}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) (hd : ExteriorCoefficients d R)
    {p} (hp : p ∈ exteriorDomain h R) : streamFactor a h C d p = 0 := by
  apply BaseResidual.physicalProfile_zero_of_all
  intro n
  exact hd.average hR n hp.2 (physical_eta_mem hh hh1 hp.1)

noncomputable def leadingAngular (h C : ℝ) (d : Coefficients) : PhysicalProfile :=
  fun p => C⁻¹ * pullback h (-CoordinateAlgebra.A h - 1 / 2) (d.phi 0) p

noncomputable def leadingPressure (h : ℝ) (d : Coefficients) : PhysicalProfile :=
  pullback h (-2 * CoordinateAlgebra.A h) (d.pressure 0)

theorem exterior_swirl_derivative {a} (ha : StrictMono a) {h C R}
    {d} (hh : 0 < h) (hh1 : h < 1 / 2) (hds : SmoothCoefficients d)
    (hd : ExteriorCoefficients d R) {p} (hp : p ∈ exteriorDomain h R) :
    AxisymmetricFields.partialS (swirlPotential a h C d) p = -leadingAngular h C d p := by
  rw [partialS_swirlPotential ha hh hh1 hds C hp.1,
    physicalProfile_eq_leading (fun n hn => hd.phi n hn _ hp.2 (physical_eta_mem hh hh1 hp.1))]
  simp only [leadingAngular]
  ring

attribute [local simp] AxisymmetricResidual.velocity

attribute [local simp] AxisymmetricResidual.lift

attribute [local simp] AxisymmetricResidual.pack

attribute [local simp] AxisymmetricResidual.componentX

attribute [local simp] AxisymmetricResidual.componentY

attribute [local simp] coordinateVector

theorem exterior_velocity_eq_leading {a} (ha : StrictMono a) {h C R}
    {d} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    {z} (hz : z ∈ cartesianExterior h R) :
    baseVelocity a h C d z =
      AxisymmetricResidual.velocity (fun _ => 0) (leadingAngular h C d) (fun _ => 0) z := by
  let p := AxisymmetricFields.profilePoint z.1 z.2
  have hp : p ∈ exteriorDomain h R := hz
  have hH : DifferentiableAt ℝ (streamFactor a h C d) p :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hds C 0) _ hp.1).differentiableAt (by simp)
  have hK : DifferentiableAt ℝ (swirlPotential a h C d) p :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hds C 1) _ hp.1).differentiableAt (by simp)
  have he := (fun {a : ℕ → ℕ} {h C R : ℝ} {d : Coefficients}
      (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) (hd : ExteriorCoefficients d R)
      {p : PhysicalPoint} (hp : p ∈ exteriorDomain h R) ↦ show streamFactor a h C d =ᶠ[𝓝 p] (fun _ => 0) by
      filter_upwards [(exteriorDomain_isOpen hh hh1 R).mem_nhds hp] with y hy
      exact exterior_stream_zero hh hh1 hR hd hy) (a := a) (C := C) hh hh1 hR hd hp
  have h0 := he.self_of_nhds
  have hS : AxisymmetricFields.partialS (streamFactor a h C d) p = 0 := by
    simp [AxisymmetricFields.partialS, he.fderiv_eq]
  have hZ : AxisymmetricFields.partialZ (streamFactor a h C d) p = 0 := by
    simp [AxisymmetricFields.partialZ, he.fderiv_eq]
  have hsw := exterior_swirl_derivative (C := C) ha hh hh1 hds hd hp
  dsimp [p] at h0 hS hZ hsw
  ext i
  fin_cases i
  · change baseVelocity a h C d z 0 = _
    rw [show baseVelocity a h C d z 0 = _ from AxisymmetricFields.velocity_zero _ _ _ _ hH hK]
    simp [hZ, hsw]
  · change baseVelocity a h C d z 1 = _
    rw [show baseVelocity a h C d z 1 = _ from AxisymmetricFields.velocity_one _ _ _ _ hH hK]
    simp [hZ, hsw]
  · change baseVelocity a h C d z 2 = _
    rw [show baseVelocity a h C d z 2 = _ from AxisymmetricFields.velocity_two _ _ _ _ hH hK]
    simp [h0, hS]

/-- Exact physical leading identities suffice for the exterior comparison;
there is no hypothesis about the summed velocity or residual. -/
theorem exterior_base_eq_heat {a} (ha : StrictMono a) {h C R K}
    {d} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    (hphi : EqOn (leadingAngular h C d) (heatCoefficient K h) (exteriorDomain h R))
    (hp : EqOn (leadingPressure h d) (heatPressure K h) (exteriorDomain h R)) :
    EqOn (baseVelocity a h C d) (heatVelocity K h) (cartesianExterior h R) ∧
      EqOn (basePressure a h C d) (heatPressureField K h) (cartesianExterior h R) := by
  constructor <;> intro z hz
  · rw [exterior_velocity_eq_leading ha hh hh1 hR hds hd hz]
    unfold AxisymmetricResidual.velocity heatVelocity AxisymmetricResidual.componentX
      AxisymmetricResidual.componentY AxisymmetricResidual.lift
    rw [hphi hz]
    rfl
  · rw [(fun {a : ℕ → ℕ} {h C R : ℝ} {d : Coefficients}
          (hh : 0 < h) (hh1 : h < 1 / 2) (hd : ExteriorCoefficients d R)
          {z : SpaceTime} (hz : z ∈ cartesianExterior h R) ↦ show basePressure a h C d z = AxisymmetricResidual.pressure (leadingPressure h d) z by
            apply physicalProfile_eq_leading
            intro n hn
            exact hd.pressure n hn _ hz.2 (physical_eta_mem hh hh1 hz.1)) hh hh1 hd hz]
    exact hp hz

theorem exterior_base_residual_zero {a} (ha : StrictMono a) {h C R K}
    {d} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    (hphi : EqOn (leadingAngular h C d) (heatCoefficient K h) (exteriorDomain h R))
    (hp : EqOn (leadingPressure h d) (heatPressure K h) (exteriorDomain h R))
    {z} (hz : z ∈ cartesianExterior h R) :
    navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 = 0 := by
  have he := exterior_base_eq_heat ha hh hh1 hR hds hd hphi hp
  have heq := ResidualRegularity.residual_eqOn (cartesianExterior_isOpen hh hh1 R) he.1 he.2 hz
  change navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 =
    navierStokesResidual (heatVelocity K h) (heatPressureField K h) z.1 z.2 at heq
  rw [heq]
  apply (fun C {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
      {t : ℝ} {x : Space} (ht : t < 1) hs ↦ show navierStokesResidual (heatVelocity C h) (heatPressureField C h) t x = 0 by
      unfold heatVelocity heatPressureField
      rw [TerminalStress.pureSwirl_navierStokesResidual
        ((heatCoefficient_smoothAt C hh ht hs).of_le (nat_le_infty 2))
        ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp)),
        heatPressure_partialS C hh hh1 ht hs, heatPressure_partialZ C hh hh1 ht hs,
        heatCoefficient_residual_zero C hh hh1 ht hs]
      simp) K hh hh1 hz.1
  have hx : 0 < (cartesianChart h z).2.1 := hR.trans_lt hz.2
  change 0 < AxisymmetricFields.radialEnergy z.2 / _ at hx
  exact (div_pos_iff.1 hx).resolve_right ((not_lt_of_ge (AxisymmetricFields.radialEnergy_nonneg z.2)) ·.1) |>.1

end ExteriorSummation

section PressureScaling

end PressureScaling

section ClosedTimeRegularity

noncomputable def closedHeatDomain : Set PhysicalPoint := {p | p.1 ≤ 1 ∧ 0 < p.2.1}

theorem heatCoefficient_sq_scaled C h {p : PhysicalPoint} (hs : 0 < p.2.1)
    {v} (hv : 0 < v) :
    heatCoefficient C h (p.1, (p.2.1 * v, p.2.2)) ^ 2 =
      (C ^ 2 / 2 * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h - 1)) *
        TerminalPressure.heatDensity h ((1 - p.1) / p.2.1) v := by
  rw [heatCoefficient, TerminalPressure.swirlCoefficient_sq C h (fun _ => 1) (mul_pos hs hv),
    mul_rpow hs.le hv.le]
  rw [(show 2 * (1 - p.1) / (p.2.1 * v) = 2 * ((1 - p.1) / p.2.1) / v by ring)]
  unfold TerminalPressure.heatDensity TerminalPressure.pressureWeight
  ring

/-- Joint one-sided smoothness at `t=1` at every positive physical radius. -/
theorem heatCoefficient_contDiffOn_closed C {h} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatCoefficient C h) closedHeatDomain := by
  rw [show heatCoefficient C h = (fun p => TerminalStress.physicalHeat C (1 + h) p /
    sqrt (2 * p.2.1)) from funext (heatCoefficient_eq C h)]
  exact (((contDiffOn_const (c := C)).mul ((RadialHeatProfile.spatialProfile_joint_contDiffOn (by linarith)).comp
        (contDiffOn_snd.fst.prodMk (contDiffOn_const.sub contDiffOn_fst))
        (fun _ hp => ⟨hp.2, sub_nonneg.2 hp.1⟩) : ContDiffOn ℝ ∞ (fun p =>
        RadialHeatProfile.spatialProfile (1 + h) (1 - p.1) p.2.1) closedHeatDomain)).div ((contDiffOn_const.mul contDiffOn_snd.fst).sqrt (fun _ hp => by have := hp.2; positivity) : ContDiffOn ℝ ∞ (fun p => sqrt (2 * p.2.1)) closedHeatDomain)
      (fun _ hp => (sqrt_pos.2 (by have := hp.2; positivity)).ne'))

theorem heatPressure_contDiffOn_closed C {h} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatPressure C h) closedHeatDomain := by
  apply ((contDiffOn_const.mul (contDiffOn_snd.fst.rpow_const_of_ne (fun _ hp => hp.2.ne') : ContDiffOn ℝ ∞ (fun p =>
      p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h)) closedHeatDomain)).mul ((TerminalPressure.heatPressureFactor_contDiffOn hh).comp ((contDiffOn_const.sub contDiffOn_fst).div contDiffOn_snd.fst (fun _ hp => hp.2.ne') : ContDiffOn ℝ ∞ (fun p => (1 - p.1) / p.2.1) closedHeatDomain)
          (fun _ hp => div_nonneg (sub_nonneg.2 hp.1) hp.2.le))).congr
  intro p hp
  exact (fun {p : PhysicalPoint} (hs : 0 < p.2.1) ↦ show heatPressure C h p =
   -(C ^ 2 / 2) * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h) *
   TerminalPressure.heatPressureFactor h ((1 - p.1) / p.2.1) by
      let g : ℝ → ℝ := fun s => heatCoefficient C h (p.1, (s, p.2.2)) ^ 2
      change -(∫ s in Ioi p.2.1, g s) = _
      rw [(show (∫ s in Ioi p.2.1, g s) = p.2.1 * (∫ v in Ioi (1 : ℝ), g (p.2.1 * v)) by rw [(integral_comp_mul_left_Ioi g 1 hs), mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]), (show (∫ v in Ioi (1 : ℝ), g (p.2.1 * v)) =
          (C ^ 2 / 2 * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h - 1)) *
            TerminalPressure.heatPressureFactor h ((1 - p.1) / p.2.1) by
          rw [TerminalPressure.heatPressureFactor, ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          exact heatCoefficient_sq_scaled C h hs (zero_lt_one.trans hv)), rpow_sub hs, rpow_one]
      field_simp) hp.2

end ClosedTimeRegularity

section NominalExterior

open AssembledSlowBase

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

noncomputable def nominalHeatSwitch : ℝ := OutgoingDilation.switchRadius F W.controls.radius

noncomputable def nominalExteriorRadius : ℝ :=
  max (nominalOuterX W) (max W.controls.radius (nominalHeatSwitch W * exp 3))

noncomputable def nominalHeatNormalization : ℝ :=
  PhysicalHeatCoordinates.normalization F.data (nominalHeatSwitch W)

theorem nominalHeatSwitch_pos : 0 < nominalHeatSwitch W :=
  OutgoingDilation.switchRadius_pos F W.controls.radius W.controls.radius_pos

theorem nominalExteriorRadius_pos : 0 < nominalExteriorRadius W :=
  (nominalOuterX_pos W).trans_le (le_max_left _ _)

theorem nominalExteriorRadius_ge_outer : nominalOuterX W ≤ nominalExteriorRadius W := le_max_left _ _

theorem nominalExteriorRadius_ge_radius : W.controls.radius ≤ nominalExteriorRadius W :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem nominalExteriorRadius_ge_late : nominalHeatSwitch W * exp 3 ≤ nominalExteriorRadius W :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem nominalExteriorRadius_gt_switch : nominalHeatSwitch W < nominalExteriorRadius W := (lt_mul_of_one_lt_right (nominalHeatSwitch_pos W) (Real.one_lt_exp_iff.2 (by norm_num) : (1 : ℝ) < Real.exp 3)).trans_le
    (nominalExteriorRadius_ge_late W)

theorem nominal_leadingAngular_eq_pullback {p}
    (ht : p.1 < 1) (hX : 0 ≤ X F.data.h p) :
    leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p =
      pullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f p := by
  have hc := (nominalCoefficients_zero_fields W hX (abs_le.2 (physical_eta_mem F.data.h_pos F.data.h_lt_half ht))).1
  simp [physicalChart_eq] at hc
  unfold leadingAngular pullback
  rw [hc]
  field_simp [W.axis.normalization_pos.ne']

theorem nominal_late_ratio {X} (hX : nominalExteriorRadius W < X) :
    3 ≤ log (X / nominalHeatSwitch W) + 1 / 5 := by
  have hl := (lt_log_iff_exp_lt (div_pos ((nominalExteriorRadius_pos W).trans hX : 0 < X) (nominalHeatSwitch_pos W) : 0 < X / nominalHeatSwitch W)).2 (show exp (3 : ℝ) < X / nominalHeatSwitch W by
      apply (lt_div_iff₀ (nominalHeatSwitch_pos W)).2
      rw [mul_comm]
      exact (nominalExteriorRadius_ge_late W).trans_lt hX)
  linarith

theorem nominal_angular_pure_heat {p}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p =
      heatCoefficient (nominalHeatNormalization W) F.data.h p := by
  have hq := q_pos F.data.h_pos F.data.h_lt_half hp.1
  have hX : 0 < X F.data.h p := (nominalExteriorRadius_pos W).trans hp.2
  have hs : 0 < p.2.1 := (div_pos_iff.1 hX).resolve_right
    ((not_lt_of_ge hq.le) ·.2) |>.1
  have he : eta F.data.h p ∈ HeatedOutgoing.parameterDomain :=
    physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  rw [nominal_leadingAngular_eq_pullback W hp.1 hX.le,
    (fun h {f E : InnerProfile} {p : PhysicalPoint}
      (hq : 0 < q h p) (hs : 0 < p.2.1)
      (he : E (inner h p) = sqrt (2 * X h p) * f (inner h p)) ↦ show pullback h (-CoordinateAlgebra.A h - 1 / 2) f p =
        q h p ^ (-CoordinateAlgebra.A h) * E (inner h p) / sqrt (2 * p.2.1) by
        have hA : sqrt (2 * p.2.1) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
        rw [he]
        unfold pullback
        rw [X, show 2 * (p.2.1 / q h p) = (2 * p.2.1) / q h p by ring,
          sqrt_div (by positivity : 0 ≤ 2 * p.2.1) (q h p), sqrt_eq_rpow (q h p),
          rpow_sub hq]
        field_simp) F.data.h hq hs (W.E_eq_sqrt_f hX), ((W.heat_agreement ((W.controls.heatJoin_lt_radius.trans_le (nominalExteriorRadius_ge_radius W)).trans hp.2 : W.controls.heatJoin < X F.data.h p) he).2.1.trans
            (HeatedOutgoing.E_after_switch F W.controls.radius W.heat.physical.coefficients
              (eta F.data.h p) (X F.data.h p) W.controls.radius_pos ((nominalExteriorRadius_gt_switch W).le.trans hp.2.le : nominalHeatSwitch W ≤ X F.data.h p)) : W.E (inner F.data.h p) =
      ParametricHeatTail.physicalEdit F.data (nominalHeatSwitch W) (eta F.data.h p) (X F.data.h p))]
  change PhysicalHeatCoordinates.editedAngular F.data (nominalHeatSwitch W) p /
    sqrt (2 * p.2.1) = _
  rw [PhysicalHeatCoordinates.editedAngular_eq_pure_heat F.data (nominalHeatSwitch_pos W)
    F.data.h_lt_half hp.1 hs (nominal_late_ratio W hp.2), heatCoefficient_eq]
  rfl

/-- The nominal pressure is the actual squared regular swirl integral. -/
theorem nominal_pressure_regular_integral {X eta} (hX : 0 ≤ X)
    (he : eta ∈ HeatedOutgoing.parameterDomain) :
    W.Pi (X, eta) = -(∫ u in Ioi X, W.f (u, eta) ^ 2) := by
  rw [W.pressure_canonical hX he]
  rw [(show (∫ u in Ioi X, W.E (u, eta) ^ 2 / u) =
      ∫ u in Ioi X, 2 * W.f (u, eta) ^ 2 by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu0 := hX.trans_lt hu
      change W.E (u, eta) ^ 2 / u = 2 * W.f (u, eta) ^ 2
      rw [W.E_eq_sqrt_f (p := (u, eta)) hu0, mul_pow, sq_sqrt (by positivity)]
      field_simp), integral_const_mul]
  ring

theorem nominal_pressure_pullback {p}
    (ht : p.1 < 1) (hX : 0 ≤ X F.data.h p) :
    leadingPressure F.data.h (nominalCoefficients W) p =
      TerminalStress.canonicalPressure
        (pullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f) p := by
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half ht
  have hc := (nominalCoefficients_zero_fields W hX (abs_le.2 he)).2.2
  simp [physicalChart_eq] at hc
  have hp := (fun (h b : ℝ) f {p : PhysicalPoint}
      (hq : 0 < q h p) ↦ show TerminalStress.canonicalPressure (pullback h b f) p =
        q h p ^ (2 * b + 1) * (-(∫ u in Ioi (X h p), f (u, eta h p) ^ 2)) by
      let g : ℝ → ℝ := fun s => pullback h b f (p.1, (s, p.2.2)) ^ 2
      have hA := integral_comp_mul_left_Ioi g (X h p) hq
      rw [(show q h p * X h p = p.2.1 by
          unfold X
          exact mul_div_cancel₀ _ hq.ne')] at hA
      change -(∫ s in Ioi p.2.1, g s) = _
      rw [(show (∫ s in Ioi p.2.1, g s) = q h p * (∫ u in Ioi (X h p), g (q h p * u)) by rw [hA, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]), (show (fun u => g (q h p * u)) =
          (fun u => (q h p ^ b) ^ 2 * f (u, eta h p) ^ 2) by
          funext u
          simp [g, (fun (h b : ℝ) f {p : PhysicalPoint}
            (hq : 0 < q h p) u ↦ show pullback h b f (p.1, (q h p * u, p.2.2)) = q h p ^ b * f (u, eta h p) by
              change q h p ^ b * f (q h p * u / q h p, eta h p) = _
              rw [mul_div_cancel_left₀ _ hq.ne']) h b f hq u, mul_pow]), integral_const_mul, ← mul_assoc, (show q h p * (q h p ^ b) ^ 2 = q h p ^ (2 * b + 1) by
          rw [← rpow_natCast, ← rpow_mul hq.le, rpow_add hq, rpow_one]
          norm_num only
          rw [mul_comm b 2]
          ring)]
      ring) F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f
    (q_pos F.data.h_pos F.data.h_lt_half ht)
  rw [show 2 * (-CoordinateAlgebra.A F.data.h - 1 / 2) + 1 =
    -2 * CoordinateAlgebra.A F.data.h by ring] at hp
  unfold leadingPressure pullback
  rw [hc]
  change q F.data.h p ^ (-2 * CoordinateAlgebra.A F.data.h) *
    W.Pi (X F.data.h p, eta F.data.h p) = _
  rw [nominal_pressure_regular_integral W hX (show eta F.data.h p ∈ HeatedOutgoing.parameterDomain from he)]
  exact hp.symm

theorem nominal_pressure_pure_heat {p}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingPressure F.data.h (nominalCoefficients W) p =
      heatPressure (nominalHeatNormalization W) F.data.h p := by
  rw [nominal_pressure_pullback W hp.1 ((nominalExteriorRadius_pos W).trans hp.2 : 0 < X F.data.h p).le]
  apply (fun {F G : PhysicalProfile} {p : PhysicalPoint}
      (he : ∀ s : ℝ, p.2.1 < s → F (p.1, (s, p.2.2)) = G (p.1, (s, p.2.2))) ↦ show TerminalStress.canonicalPressure F p = TerminalStress.canonicalPressure G p by
      unfold TerminalStress.canonicalPressure
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => congrArg (fun x => x ^ 2) (he s hs)))
  intro s hs
  have hx' : nominalExteriorRadius W < X F.data.h (p.1, (s, p.2.2)) := hp.2.trans (div_lt_div_of_pos_right hs (q_pos F.data.h_pos F.data.h_lt_half hp.1))
  rw [← nominal_leadingAngular_eq_pullback W (p := (p.1, (s, p.2.2))) hp.1
    ((nominalExteriorRadius_pos W).trans hx').le]
  exact nominal_angular_pure_heat W (⟨hp.1, hx'⟩ : (p.1, (s, p.2.2)) ∈ exteriorDomain F.data.h (nominalExteriorRadius W))

end NominalExterior

section TerminalExtension

noncomputable def closedCartesianHeatDomain : Set SpaceTime :=
  {z | z.1 ≤ 1 ∧ 0 < AxisymmetricFields.radialEnergy z.2}

theorem heatVelocity_eq_angularVector C h z :
    heatVelocity C h z = heatCoefficient C h (AxisymmetricFields.profilePoint z.1 z.2) •
      BaseResidual.angularVector z := by
  ext i
  fin_cases i <;>
    simp [heatVelocity, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.lift, BaseResidual.angularVector, coordinateVector, Fin.ext_iff] <;> ring

/-- The exact exterior solution is jointly smooth up to the terminal time
on every region of positive physical radius, in Cartesian coordinates. -/
theorem heatVelocity_contDiffOn_closed C {h} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatVelocity C h) closedCartesianHeatDomain := by
  rw [(funext (heatVelocity_eq_angularVector C h) : heatVelocity C h = (fun z =>
      heatCoefficient C h (AxisymmetricFields.profilePoint z.1 z.2) • BaseResidual.angularVector z))]
  exact ((heatCoefficient_contDiffOn_closed C hh).comp
      (AxisymmetricFields.contDiff_profilePoint (n := ∞)).contDiffOn
      (show MapsTo (fun z => AxisymmetricFields.profilePoint z.1 z.2)
        closedCartesianHeatDomain closedHeatDomain from fun _ hz => hz)).smul BaseResidual.angularVector_smooth.contDiffOn

theorem heatPressureField_contDiffOn_closed C {h} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatPressureField C h) closedCartesianHeatDomain :=
  (heatPressure_contDiffOn_closed C hh).comp
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).contDiffOn
    (show MapsTo (fun z => AxisymmetricFields.profilePoint z.1 z.2)
      closedCartesianHeatDomain closedHeatDomain from fun _ hz => hz)

open AssembledSlowBase

end TerminalExtension

end NavierStokes.BaseExterior
