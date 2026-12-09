module

public import NavierStokes.R3.PositiveTimeForce
public import NavierStokes.R3.CompactEnergy
public import NavierStokes.R3ActualCandidate
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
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

@[expose] public section

/-!
# The full whole-space candidate from the selected construction

The selected construction supplies its actual compact spatial fields and a
globally smooth force. A smooth time cutoff preserves the equation and puts
the force's entire topological support strictly inside positive time. The
whole-space energy estimate then gives one bound up to the singular time.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokesR3.ActualCandidate
open scoped Topology ContDiff

open NavierStokes.ProblemStatement
open NavierStokes

theorem localized_velocity_tsupport A B t :
    tsupport (fun x => R3CompactCandidate.velocity A B (t, x)) ⊆
      SpatialLocalization.supportCylinder := by
  apply closure_minimal _ SpatialLocalization.isClosed_supportCylinder
  intro x hx
  by_contra h
  exact hx (R3CompactCandidate.velocity_supported A B t x h)

theorem compactForce_smooth {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (R3CompactCandidate.compactForce f) :=
  (R3CompactCandidate.outerCutoff_smooth.comp contDiff_snd).smul hf

/-- Preserve the original localized velocity and pressure, and use a force
whose compact support is separated from time zero. -/
theorem of_localized_fields {A B} {P} {f}
    (h : CandidateProperties
      (R3CompactCandidate.periodicVelocity A B) (R3CompactCandidate.periodicPressure P) f)
    (hf : ContDiff ℝ ∞ f) :
    ProblemStatement.CandidateProperties 1
      (R3CompactCandidate.velocity A B) (R3CompactCandidate.pressure P)
      (PositiveTimeForce.force (R3CompactCandidate.compactForce f))
      SpatialLocalization.supportCylinder := by
  have hc := R3CompactCandidate.of_localized_fields h
  have hF := PositiveTimeForce.force_contDiff (compactForce_smooth hf)
  have hA := PositiveTimeForce.force_compactPositiveTimeSupport
    R3CompactCandidate.outerSupport_compact ((fun f t x
      (hx : x ∉ R3CompactCandidate.outerSupport) ↦ show R3CompactCandidate.compactForce f (t, x) = 0 by simp [R3CompactCandidate.compactForce, R3CompactCandidate.outerCutoff_zero_outside hx]) f)
  have hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      navierStokesResidual (R3CompactCandidate.velocity A B)
        (R3CompactCandidate.pressure P) t x =
        PositiveTimeForce.force (R3CompactCandidate.compactForce f) (t, x) := by
    intro t ht x
    by_cases hC : t < 3 / 8
    · have hB := (fun (A B : VelocityField) P
      {t : ℝ} ht x ↦ show navierStokesResidual (R3CompactCandidate.velocity A B)
        (R3CompactCandidate.pressure P) t x = 0 by
        unfold R3CompactCandidate.velocity R3CompactCandidate.pressure
        exact ResidualRegularity.residual_eq_zero_of_eventually_zero (z := (t, x))
          ((fun {u : VelocityField} {t : ℝ}
            (ht : |t| < 3 / 8) x ↦ show TimeLocalization.activatedVelocity u =ᶠ[𝓝 (t, x)] (fun _ => 0) by
              have hn : {z | |z.1| < 3 / 8} ∈ 𝓝 (t, x) :=
                (isOpen_lt continuous_fst.abs continuous_const).mem_nhds ht
              filter_upwards [hn] with z hz
              exact TimeLocalization.activatedVelocity_zero_early u hz.le z.2)
            (u := fun z => SpatialLocalization.cutVelocity A z + SpatialLocalization.cutPotential B z)
            ht x)
          ((fun {p : PressureField} {t : ℝ}
            (ht : |t| < 3 / 8) x ↦ show TimeLocalization.activatedPressure p =ᶠ[𝓝 (t, x)] (fun _ => 0) by
              filter_upwards [((isOpen_lt continuous_fst.abs continuous_const).mem_nhds ht : {z | |z.1| < 3 / 8} ∈ 𝓝 (t, x))] with z hz
              exact TimeLocalization.activatedPressure_zero_early p hz.le z.2) (p := SpatialLocalization.cutPressure P) ht x)) A B P
        (by rwa [abs_of_pos ht.1]) x
      rw [hB, PositiveTimeForce.force_eq_zero ((hc.navier_stokes t ht x).symm.trans hB : R3CompactCandidate.compactForce f (t, x) = 0)]
    · rw [PositiveTimeForce.force_eq ⟨le_of_not_gt hC, ht.2.le⟩ x]
      exact hc.navier_stokes t ht x
  refine {
    velocity_smooth := hc.velocity_smooth
    pressure_smooth := hc.pressure_smooth
    support_compact := SpatialLocalization.isCompact_supportCylinder
    velocity_support := fun t _ => localized_velocity_tsupport A B t
    pressure_support := fun t _ => (fun P t ↦ show tsupport (fun x => R3CompactCandidate.pressure P (t, x)) ⊆
        SpatialLocalization.supportCylinder by
        apply closure_minimal _ SpatialLocalization.isClosed_supportCylinder
        intro x hx
        by_contra h
        exact hx (R3CompactCandidate.pressure_supported P t x h)) P t
    force_smooth := hF
    force_support := hA
    zero_initial_velocity := hc.zero_initial_velocity
    divergence_free := hc.divergence_free
    navier_stokes := ?_
    energy_bounded := ?_
    speed_unbounded := hc.speed_unbounded
  }
  · aesop
  · exact CompactEnergy.uniform_finite_energy SpatialLocalization.isCompact_supportCylinder
      hc.velocity_smooth hc.pressure_smooth (fun t _ => localized_velocity_tsupport A B t)
      hF hA.1 hc.zero_initial_velocity
      (fun t ht => hc.divergence_free t ⟨ht.1.le, ht.2⟩) hNS

/-- Both fields are identically zero on an initial time interval, so a
delayed parabolic rescaling can be smoothly extended by zero. -/
theorem selected_candidate_one_with_initial_rest :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      ProblemStatement.CandidateProperties 1 u p f K ∧
        ∀ t, |t| ≤ 3 / 8 → ∀ x,
          u (t, x) = 0 ∧ p (t, x) = 0 := by
  obtain ⟨a, _, ea, eb, ep, forcing, hc, hf, _⟩ :=
    ActualCandidateAssembly.selected_witness
  refine ⟨_, _, _, _, of_localized_fields hc hf, ?_⟩
  intro t ht x
  exact ⟨TimeLocalization.activatedVelocity_zero_early _ ht x,
    TimeLocalization.activatedPressure_zero_early _ ht x⟩

end NavierStokesR3.ActualCandidate
