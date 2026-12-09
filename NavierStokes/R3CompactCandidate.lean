module

public import NavierStokes.CompactSpatialForceDecay
public import NavierStokes.PeriodicResidualLimits
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.FunProp.Elab

@[expose] public section

/-!
# The compact whole-space fields behind the periodic construction

Keep the cut potential, direct field, and pressure before periodization.
They agree locally with the periodic fields on the inner cube, and vanish
outside the fixed support cylinder. A second, larger cutoff applied to the
already extended smooth force gives a force on `ℝ³` with compact spatial
support. Locality of the derivatives proves the exact equation.

This construction makes no uniqueness assertion about comparison solutions.
-/

noncomputable section

namespace NavierStokes.R3CompactCandidate

open Set Filter ProblemStatement SpatialLocalization
open scoped ContDiff Topology

/-- The whole-space candidate conditions needed for option (C). -/
structure Properties (u : VelocityField) (p : PressureField) (f : VelocityField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  force_smooth : ContDiffOn ℝ ∞ f futureDomain
  velocity_support : ∃ K, IsCompact K ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, x ∉ K → u (t, x) = 0
  pressure_support : ∃ K, IsCompact K ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, x ∉ K → p (t, x) = 0
  force_support : ∃ K, IsCompact K ∧ CompactSpatialForceDecay.SupportedIn K f
  zero_initial_velocity : ∀ x, u (0, x) = 0
  force_time_support : CompactFutureTimeSupport f
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual u p t x = f (t, x)
  speed_unbounded : SpeedUnboundedAtOne u

def outerCutoff (x : Space) : ℝ := spatialCutoff ((1 / 2 : ℝ) • x)

def outerSupport : Set Space := (fun x => (2 : ℝ) • x) '' supportCylinder

theorem outerSupport_compact : IsCompact outerSupport :=
  isCompact_supportCylinder.image (by fun_prop)

theorem outerCutoff_smooth : ContDiff ℝ ∞ outerCutoff :=
  spatialCutoff_contDiff.comp (by fun_prop)

theorem outerCutoff_one {x} (hx : x ∈ supportCylinder) : outerCutoff x = 1 := by
  have hr := hx.1
  have hz := hx.2
  change radialSquare x ≤ 1 / 16 at hr
  exact congrArg₂ (· * ·) (SmoothCutoffs.cutoff_one_of_abs_le (show |16 * radialSquare ((1 / 2 : ℝ) • x)| ≤ 1 / 2 by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (radialSquare_nonneg _))]
      simp [radialSquare, PiLp.smul_apply, smul_eq_mul] at hr ⊢
      linarith))
    (SmoothCutoffs.cutoff_one_of_abs_le (show |4 * ((1 / 2 : ℝ) • x) 2| ≤ 1 / 2 by
        simp [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
        norm_num
        linarith)) |>.trans (one_mul 1)

theorem outerCutoff_zero_outside {x} (hx : x ∉ outerSupport) : outerCutoff x = 0 := by
  by_contra h
  apply hx
  refine ⟨(1 / 2 : ℝ) • x, (spatialCutoff_support_subset h : (1 / 2 : ℝ) • x ∈ supportCylinder), ?_⟩
  simp [smul_smul]

theorem supportCylinder_inner {x} (hx : x ∈ supportCylinder) :
    x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  have hb := supportCylinder_coordinate_bound hx i
  change |x i| < 1 - 1 / 4
  linarith

def compactForce (f : VelocityField) : VelocityField := fun z => outerCutoff z.2 • f z

theorem compactForce_smooth {f : VelocityField} (hf : ContDiffOn ℝ ∞ f futureDomain) :
    ContDiffOn ℝ ∞ (compactForce f) futureDomain :=
  (outerCutoff_smooth.comp contDiff_snd).contDiffOn.smul hf

theorem eventually_zero_outside {V} [Zero V] {g : SpaceTime → V}
    (hg : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    {z} (hz : z.2 ∉ supportCylinder) : g =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [((isClosed_supportCylinder.isOpen_compl.preimage continuous_snd).mem_nhds hz : {z | z.2 ∉ supportCylinder} ∈ 𝓝 z)] with y hy
  exact hg y.1 y.2 hy

theorem local_model_smooth {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g G : SpaceTime → V} (hG : ContDiffOn ℝ ∞ G preSingularDomain)
    (hs : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    (he : ∀ z, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
      G =ᶠ[𝓝 z] g) : ContDiffOn ℝ ∞ g preSingularDomain := by
  intro z hz
  by_cases hx : z.2 ∈ supportCylinder
  · exact (hG z hz).congr_of_eventuallyEq
      ((he z (supportCylinder_inner hx)).symm.filter_mono nhdsWithin_le_nhds)
      (he z (supportCylinder_inner hx)).self_of_nhds.symm
  · exact contDiffWithinAt_const.congr_of_eventuallyEq
      ((eventually_zero_outside hs hx).filter_mono nhdsWithin_le_nhds) (hs z.1 z.2 hx)

theorem local_model_equation {u U : VelocityField} {p P : PressureField} {f}
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p)
    {t} (hNS : ∀ x, navierStokesResidual U P t x = f (t, x)) :
    ∀ x, navierStokesResidual u p t x = compactForce f (t, x) := by
  intro x
  by_cases hx : x ∈ supportCylinder
  · have hi := supportCylinder_inner hx
    rw [← ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi), hNS]
    simp [compactForce, outerCutoff_one hx]
  · have hA := ResidualRegularity.residual_eq_zero_of_eventually_zero
      (eventually_zero_outside hu (z := (t, x)) hx)
      (eventually_zero_outside hp (z := (t, x)) hx)
    rw [hA]
    by_cases hχ : outerCutoff x = 0
    · simp [compactForce, hχ]
    · have hi := (fun {x : Space} (hx : outerCutoff x ≠ 0) ↦ show x ∈ PeriodicLocalization.innerCube (1 / 4) by
        intro i
        have hb := supportCylinder_coordinate_bound (spatialCutoff_support_subset hx : (1 / 2 : ℝ) • x ∈ supportCylinder) i
        simp [PiLp.smul_apply, smul_eq_mul, abs_mul] at hb
        norm_num at hb
        change |x i| < 1 - 1 / 4
        linarith) hχ
      have he := ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi)
      rw [hNS, hA] at he
      simp [compactForce, he]

/-- Extract a compact whole-space candidate from its periodic local model. -/
theorem of_periodic_local_model {u U : VelocityField} {p P : PressureField} {f}
    (h : CandidateProperties U P f)
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p) :
    Properties u p (compactForce f) := by
  refine ⟨local_model_smooth h.velocity_smooth hu heu,
    local_model_smooth h.pressure_smooth hp hep, compactForce_smooth h.force_smooth,
    ⟨supportCylinder, isCompact_supportCylinder, fun t _ => hu t⟩,
    ⟨supportCylinder, isCompact_supportCylinder, fun t _ => hp t⟩,
    ⟨outerSupport, outerSupport_compact, (show CompactSpatialForceDecay.SupportedIn outerSupport (compactForce f) by
        intro t ht x hx
        simp [compactForce, outerCutoff_zero_outside hx])⟩, ?_,
    (fun {f : VelocityField} hf ↦ show CompactFutureTimeSupport (compactForce f) by
        obtain ⟨T, hT, hz⟩ := hf
        exact ⟨T, hT, fun t ht x => by simp [compactForce, hz t ht x]⟩) h.force_time_support,
    fun t ht => (fun {u U : VelocityField}
      (hs : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
      (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
        U =ᶠ[𝓝 z] u) {t : ℝ}
      (hd : ∀ x, spatialDivergence U t x = 0) ↦ show ∀ x, spatialDivergence u t x = 0 by
        intro x
        by_cases hx : x ∈ supportCylinder <;> unfold spatialDivergence spatialDerivative
        · rw [ResidualRegularity.space_fderiv_congr (he (t, x) (supportCylinder_inner hx)).symm]
          exact hd x
        · rw [ResidualRegularity.space_fderiv_congr (eventually_zero_outside hs (z := (t, x)) hx)]
          simp) hu heu (h.divergence_free t ht),
    fun t ht => local_model_equation hu hp heu hep (h.navier_stokes t ht),
    (fun {u U : VelocityField}
      (hC : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) U)
      (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
      (hb : SpeedUnboundedAtOne U) ↦ show SpeedUnboundedAtOne u by
        intro M hM δ hδ
        obtain ⟨t, x, ht, hB, hD⟩ := hb M hM δ hδ
        let y := PeriodicResidualLimits.representative x
        have hA : UnitSpatialPeriodsOn univ (fun z => U (t, z.2)) :=
          fun _ _ z i => hC t ⟨ht.1.le, ht.2⟩ z i
        have heq : U (t, y) = U (t, x) :=
          (CompactForceDecay.periodic_integerShift hA t
            (PeriodicResidualLimits.nearestIndex x)).sub_eq x
        exact ⟨t, y, ht, hB, by rwa [← ((he (t, y) (PeriodicResidualLimits.representative_mem_innerCube x)).self_of_nhds : U (t, y) = u (t, y)), heq]⟩) h.velocity_periodic heu h.speed_unbounded⟩
  intro x
  by_cases hx : x ∈ supportCylinder
  · rw [← (heu (0, x) (supportCylinder_inner hx)).self_of_nhds]
    exact h.zero_initial_velocity x
  · exact hu 0 x hx

def velocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z => cutVelocity A z + cutPotential B z)

def pressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (cutPressure P)

def periodicVelocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z => SpatialLocalization.periodicVelocity A z +
    PeriodicLocalization.periodize (cutPotential B) z)

def periodicPressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure P)

theorem velocity_supported A B t x
    (hx : x ∉ supportCylinder) : velocity A B (t, x) = 0 := by
  have hc : spatialCutoff x = 0 := by
    by_contra hn
    exact hx (spatialCutoff_support_subset hn)
  simp [velocity, TimeLocalization.activatedVelocity, cutPotential, (image_eq_zero_of_notMem_tsupport (f := fun y => cutVelocity A (t, y))
      (fun hm => hx (cutVelocity_tsupport A t hm)) : cutVelocity A (t, x) = 0), hc]

theorem pressure_supported P t x
    (hx : x ∉ supportCylinder) : pressure P (t, x) = 0 := by
  simp [pressure, TimeLocalization.activatedPressure, cutPressure, (show spatialCutoff x = 0 by
      by_contra hn
      exact hx (spatialCutoff_support_subset hn))]

theorem velocity_locally_eq A B z
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicVelocity A B =ᶠ[𝓝 z] velocity A B := by
  filter_upwards [((periodicVelocity_eventuallyEq_cut A hz).add
      (PeriodicLocalization.periodize_eventuallyEq (cutPotential_supported B) hz))] with w hw
  change SmoothCutoffs.timeSwitch w.1 • _ = SmoothCutoffs.timeSwitch w.1 • _
  exact congrArg (fun v => SmoothCutoffs.timeSwitch w.1 • v) hw

theorem pressure_locally_eq P z
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicPressure P =ᶠ[𝓝 z] pressure P := by
  filter_upwards [periodicPressure_eventuallyEq_cut P hz] with w hw
  exact congrArg (fun p => SmoothCutoffs.timeSwitch w.1 * p) hw

/-- Use the very same three raw sums retained by `selected_witness`; no
new singular-field existence hypothesis is needed. -/
theorem of_localized_fields {A B} {P} {f}
    (h : CandidateProperties (periodicVelocity A B) (periodicPressure P) f) :
    Properties (velocity A B) (pressure P) (compactForce f) := by grind [of_periodic_local_model, velocity_supported, pressure_supported, velocity_locally_eq, pressure_locally_eq]

end NavierStokes.R3CompactCandidate
