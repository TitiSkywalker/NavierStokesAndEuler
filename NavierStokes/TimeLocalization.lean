module

public import NavierStokes.SmoothCutoffs
public import NavierStokes.ResidualCalculus
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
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
public import Init.Tactics
public import Mathlib.Tactic.Linarith.Preprocessing
public import NavierStokes.ProblemStatement

@[expose] public section

/-!
# Time localization of the actual presingular fields

The velocity and pressure are multiplied by the constructed smooth switch from
`SmoothCutoffs`. This gives zero initial velocity without an initial-value
assumption on the original field. The divergence, residual and blowup claims
below use the concrete operators and quantified blowup definition from
`ProblemStatement`.

This transformation does not construct the incoming singular fields or a smooth
global force extension. It supplies the time-switch portion of Proposition 11.4.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.TimeLocalization
open scoped Topology ContDiff

open ProblemStatement SmoothCutoffs ResidualCalculus

def activatedVelocity (u : VelocityField) : VelocityField :=
  fun z => timeSwitch z.1 • u z

def activatedPressure (p : PressureField) : PressureField :=
  fun z => timeSwitch z.1 * p z

theorem activatedVelocity_smooth (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain) :
    ContDiffOn ℝ ∞ (activatedVelocity u) preSingularDomain :=
  (timeSwitch_contDiff.comp contDiff_fst).contDiffOn.smul hu

theorem activatedPressure_smooth (p : PressureField)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) :
    ContDiffOn ℝ ∞ (activatedPressure p) preSingularDomain :=
  (timeSwitch_contDiff.comp contDiff_fst).contDiffOn.mul hp

theorem activatedVelocity_periodic (u : VelocityField) times
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (activatedVelocity u) := by
  intro t ht x i
  change timeSwitch t • u (t, x + coordinateVector i) = timeSwitch t • u (t, x)
  rw [hu t ht x i]

theorem activatedPressure_periodic (p : PressureField) times
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (activatedPressure p) := by
  intro t ht x i
  change timeSwitch t * p (t, x + coordinateVector i) = timeSwitch t * p (t, x)
  rw [hp t ht x i]

theorem activatedVelocity_zero_early u {t}
    (ht : |t| ≤ 3 / 8) x : activatedVelocity u (t, x) = 0 := by
  simp [activatedVelocity, timeSwitch_zero_of_abs_le ht, zero_smul]

theorem activatedPressure_zero_early p {t}
    (ht : |t| ≤ 3 / 8) x : activatedPressure p (t, x) = 0 := by
  simp [activatedPressure, timeSwitch_zero_of_abs_le ht, zero_mul]

/-- No hypothesis on `u (0,x)` is required. -/
theorem activatedVelocity_zero_initial u x :
    activatedVelocity u (0, x) = 0 := by grind [activatedVelocity_zero_early]

theorem activatedVelocity_eq_late u {t}
    (ht : 3 / 4 ≤ t) x : activatedVelocity u (t, x) = u (t, x) := by
  simp [activatedVelocity, timeSwitch_one_of_three_quarters_le ht, one_smul]

/-- The entire spacetime field agrees locally, so all its existing local jets
agree at every time strictly later than `3/4`. -/
theorem activatedVelocity_eventuallyEq_late u {t}
    (ht : 3 / 4 < t) x : activatedVelocity u =ᶠ[𝓝 (t, x)] u := by
  have hs : (fun z => timeSwitch z.1) =ᶠ[𝓝 (t, x)] (fun _ => 1) :=
    (timeSwitch_eventually_one ht).comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp [activatedVelocity, hz, one_smul]

theorem activatedPressure_eventuallyEq_late p {t}
    (ht : 3 / 4 < t) x : activatedPressure p =ᶠ[𝓝 (t, x)] p := by
  have hs : (fun z => timeSwitch z.1) =ᶠ[𝓝 (t, x)] (fun _ => 1) :=
    (timeSwitch_eventually_one ht).comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp [activatedPressure, hz, one_mul]

/-- Restricting to a spatial slice is smooth also at time zero, because the
slice maps entirely into the relative presingular domain. -/
theorem spatial_smooth_including_initial
    {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : SpaceTime → V) (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    t (ht : t ∈ Ico (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun x => g (t, x)) := by
  apply contDiffOn_univ.1
  exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (by
    intro x _
    exact ⟨ht, mem_univ x⟩)

theorem activatedVelocity_divergence_free (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x,
      spatialDivergence (activatedVelocity u) t x = 0 := by
  intro t ht x
  rw [(fun u
      (hu : ContDiffOn ℝ ∞ u preSingularDomain)
      t (ht : t ∈ Ico (0 : ℝ) 1) x ↦ show spatialDivergence (activatedVelocity u) t x =
        timeSwitch t * spatialDivergence u t x by
      change spatialDivergence (timeSwitch t • u ·) t x = _
      exact spatialDivergence_const_smul u t x (timeSwitch t)
        ((spatial_smooth_including_initial u hu t ht).differentiable (by simp) x)) u hu t ht x, hdiv t ht x, mul_zero]

/-- Activating the field does not remove speed blowup, because the switch is
identically one on the final quarter of the time interval. -/
theorem activatedVelocity_speed_unbounded u
    (hu : SpeedUnboundedAtOne u) : SpeedUnboundedAtOne (activatedVelocity u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hB, hA⟩ := hu M hM (min δ (1 / 4)) (lt_min hδ (by norm_num) : 0 < min δ (1 / 4 : ℝ))
  refine ⟨t, x, ht, ?_, ?_⟩
  · have hC := min_le_left δ (1 / 4 : ℝ)
    linarith
  · grind [activatedVelocity_eq_late, min_le_right]

end NavierStokes.TimeLocalization
