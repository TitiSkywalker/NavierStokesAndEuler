module

public import NavierStokes.ResidualRegularity
public import NavierStokes.SpacetimeEndpoint
public import NavierStokes.TimeLocalization
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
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
public import Init.TacticsExtra

@[expose] public section

/-!
# Extending activated physical fields to the whole open past

The physical hypotheses constrain only nonnegative times. We explicitly replace
negative-time values by zero. A zero germ at time zero makes this replacement
jointly smooth, without any assumption on the original negative-time values.
The actual residual is smooth and periodic on the whole open past and retains
the original residual's terminal germ and all of its terminal derivative data.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.PastExtension
open scoped Topology ContDiff

open ProblemStatement TimeLocalization ResidualRegularity SmoothCutoffs

abbrev pastDomain : Set SpaceTime := SpacetimeEndpoint.openPast 1

section Generic

variable {V : Type*} [NormedAddCommGroup V]

/-- Preserve nonnegative times and replace all negative-time values by zero. -/
def zeroBefore (g : SpaceTime → V) (z : SpaceTime) : V :=
  if 0 ≤ z.1 then g z else 0

theorem zeroBefore_of_nonneg (g : SpaceTime → V) {t} (ht : 0 ≤ t) x :
    zeroBefore g (t, x) = g (t, x) := by
  simp [zeroBefore, ht, ite_eq_left]

theorem zeroBefore_eventuallyEq_pos {g : SpaceTime → V} {z}
    (hz : 0 < z.1) : zeroBefore g =ᶠ[𝓝 z] g := by
  filter_upwards [((isOpen_lt continuous_const continuous_fst).mem_nhds hz : {w | 0 < w.1} ∈ 𝓝 z)] with w hw
  exact zeroBefore_of_nonneg g hw.le w.2

theorem zeroBefore_eventually_zero_at_zero {g : SpaceTime → V} x
    (hzero : g =ᶠ[𝓝 (0, x)] (fun _ => 0)) :
    zeroBefore g =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  filter_upwards [hzero] with z hz
  by_cases ht : 0 ≤ z.1
  · simpa [zeroBefore, ite_eq_left ht] using hz
  · simp [zeroBefore, ite_eq_right ht]

/-- The zero germ also preserves every local derivative at time zero. -/
theorem zeroBefore_eventuallyEq_nonneg {g : SpaceTime → V}
    (hzero : ∀ x, g =ᶠ[𝓝 (0, x)] (fun _ => 0))
    {t} (ht : 0 ≤ t) x : zeroBefore g =ᶠ[𝓝 (t, x)] g := by
  rcases lt_or_eq_of_le ht with hA | heq
  · exact zeroBefore_eventuallyEq_pos hA
  · subst t
    exact (zeroBefore_eventually_zero_at_zero x (hzero x)).trans (hzero x).symm

variable [NormedSpace ℝ V]

/-- Relative physical smoothness and a zero initial germ suffice for joint
smoothness on the entire open past. No negative-time regularity is assumed. -/
theorem zeroBefore_contDiffOn_past {g : SpaceTime → V}
    (hg : ContDiffOn ℝ ∞ g preSingularDomain)
    (hzero : ∀ x, g =ᶠ[𝓝 (0, x)] (fun _ => 0)) :
    ContDiffOn ℝ ∞ (zeroBefore g) pastDomain := by
  rintro ⟨t, x⟩ hz
  rcases lt_trichotomy t 0 with hB | heq | hA
  · have hc : ContDiffAt ℝ ∞ (fun _ => (0 : V)) (t, x) :=
      contDiffAt_const
    exact (hc.congr_of_eventuallyEq ((fun {g : SpaceTime → V} {z : SpaceTime}
      (hz : z.1 < 0) ↦ show zeroBefore g =ᶠ[𝓝 z] (fun _ => 0) by
        filter_upwards [((isOpen_lt continuous_fst continuous_const).mem_nhds hz : {w | w.1 < 0} ∈ 𝓝 z)] with w hw
        exact (fun {t : ℝ} (ht : t < 0) x ↦ show zeroBefore g (t, x) = 0 by simp [zeroBefore, not_le.2 ht, ite_false]) hw w.2) hB)).contDiffWithinAt
  · subst t
    exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpaceTime => (0 : V)) (0, x)).congr_of_eventuallyEq
      (zeroBefore_eventually_zero_at_zero x (hzero x))).contDiffWithinAt
  · exact ((smooth_at_interior hg ⟨hA, hz.1⟩ x).congr_of_eventuallyEq
      (zeroBefore_eventuallyEq_pos hA)).contDiffWithinAt

omit [NormedSpace ℝ V] in
theorem zeroBefore_periodic {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) g) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (zeroBefore g) := by
  intro t ht x i
  by_cases hA : 0 ≤ t
  · rw [zeroBefore_of_nonneg g hA, zeroBefore_of_nonneg g hA]
    exact hg t ⟨hA, ht⟩ x i
  · simp [zeroBefore, ite_eq_right hA]

end Generic

/-- Activated velocity with explicitly zero negative-time values. -/
def pastVelocity (u : VelocityField) : VelocityField := zeroBefore (activatedVelocity u)

/-- Activated pressure with explicitly zero negative-time values. -/
def pastPressure (p : PressureField) : PressureField := zeroBefore (activatedPressure p)

theorem activatedVelocity_zero_germ u x :
    activatedVelocity u =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  have hs : (fun z => timeSwitch z.1) =ᶠ[𝓝 (0, x)] (fun _ => 0) :=
    timeSwitch_eventually_zero.comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp [activatedVelocity, hz, zero_smul]

theorem activatedPressure_zero_germ p x :
    activatedPressure p =ᶠ[𝓝 (0, x)] (fun _ => 0) := by
  have hs : (fun z => timeSwitch z.1) =ᶠ[𝓝 (0, x)] (fun _ => 0) :=
    timeSwitch_eventually_zero.comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp [activatedPressure, hz, zero_mul]

theorem pastVelocity_eventuallyEq_activated u {t}
    (ht : 0 ≤ t) x :
    pastVelocity u =ᶠ[𝓝 (t, x)] activatedVelocity u :=
  zeroBefore_eventuallyEq_nonneg (activatedVelocity_zero_germ u) ht x

theorem pastPressure_eventuallyEq_activated p {t}
    (ht : 0 ≤ t) x :
    pastPressure p =ᶠ[𝓝 (t, x)] activatedPressure p :=
  zeroBefore_eventuallyEq_nonneg (activatedPressure_zero_germ p) ht x

theorem pastVelocity_eventuallyEq_late u {t}
    (ht : 3 / 4 < t) x : pastVelocity u =ᶠ[𝓝 (t, x)] u :=
  (pastVelocity_eventuallyEq_activated u (by linarith) x).trans
    (activatedVelocity_eventuallyEq_late u ht x)

theorem pastPressure_eventuallyEq_late p {t}
    (ht : 3 / 4 < t) x : pastPressure p =ᶠ[𝓝 (t, x)] p :=
  (pastPressure_eventuallyEq_activated p (by linarith) x).trans
    (activatedPressure_eventuallyEq_late p ht x)

/-- The force used by the endpoint theorem is the actual residual of the
new fields on the entire open past, including negative times. -/
def pastResidual (u : VelocityField) (p : PressureField) : VelocityField :=
  fun z => navierStokesResidual (pastVelocity u) (pastPressure p) z.1 z.2

theorem pastResidual_periodic (u : VelocityField) (p : PressureField)
    (hu : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) u)
    (hp : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) p) :
    UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastResidual u p) := residual_periods isOpen_Iio ((zeroBefore_periodic (activatedVelocity_periodic u _ hu) : UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastVelocity u))) ((zeroBefore_periodic (activatedPressure_periodic p _ hp) : UnitSpatialPeriodsOn (Iio (1 : ℝ)) (pastPressure p)))

theorem pastResidual_eq_activated u p
    {t} (ht : 0 ≤ t) x :
    pastResidual u p (t, x) =
      navierStokesResidual (activatedVelocity u) (activatedPressure p) t x :=
  residual_congr (pastVelocity_eventuallyEq_activated u ht x)
    (pastPressure_eventuallyEq_activated p ht x)

theorem pastResidual_eventuallyEq_late u p
    {t} (ht : 3 / 4 < t) x :
    pastResidual u p =ᶠ[𝓝 (t, x)] (fun z => navierStokesResidual u p z.1 z.2) :=
  residual_eventuallyEq (pastVelocity_eventuallyEq_late u ht x)
    (pastPressure_eventuallyEq_late p ht x)

/-- Any locally uniform limiting full derivative tensor transfers unchanged.
This hypothesis is not supplied by the zero extension itself. -/
theorem pastResidual_locallyUniform_limit u p
    n (L : Space → SpaceTime[×n]→L[ℝ] Space)
    (hlim : TendstoLocallyUniformly
      (fun t x => iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x))
      L (𝓝[<] (1 : ℝ))) :
    TendstoLocallyUniformly (fun t x => iteratedFDeriv ℝ n (pastResidual u p) (t, x))
      L (𝓝[<] (1 : ℝ)) := by
  intro U hU x
  obtain ⟨s, hs, hA⟩ := hlim U hU x
  refine ⟨s, hs, ?_⟩
  have hB : ∀ᶠ t in 𝓝 (1 : ℝ), 3 / 4 < t :=
    Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
  filter_upwards [hA, (hB.filter_mono nhdsWithin_le_nhds : ∀ᶠ t in 𝓝[<] (1 : ℝ), 3 / 4 < t)] with t ht hC y hy
  rw [(fun {t : ℝ} ht x ↦ show iteratedFDeriv ℝ n (pastResidual u p) (t, x) =
   iteratedFDeriv ℝ n (fun z => navierStokesResidual u p z.1 z.2) (t, x) by
      have heq := pastResidual_eventuallyEq_late u p ht x
      simpa [iteratedFDerivWithin_univ] using
        (heq.filter_mono nhdsWithin_le_nhds : pastResidual u p =ᶠ[𝓝[univ] (t, x)]
          (fun z => navierStokesResidual u p z.1 z.2)).iteratedFDerivWithin_eq (𝕜 := ℝ) heq.eq_of_nhds n) hC y]
  exact ht y hy

/-- The full derivative family required by `SpacetimeEndpoint` is supplied
by the actual derivatives of the constructed past residual. -/
theorem pastResidual_derivative_recurrence (u : VelocityField) (p : PressureField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) n z
    (hz : z.1 < 1) :
    HasFDerivAt (iteratedFDeriv ℝ n (pastResidual u p))
      (iteratedFDeriv ℝ (n + 1) (pastResidual u p) z).curryLeft z := by
  have hd := (((((show ContDiffOn ℝ ∞ (pastResidual u p) pastDomain by
        exact contDiffOn_residual (SpacetimeEndpoint.openPast_isOpen 1)
          ((zeroBefore_contDiffOn_past (activatedVelocity_smooth u hu) (activatedVelocity_zero_germ u) : ContDiffOn ℝ ∞ (pastVelocity u) pastDomain)) ((zeroBefore_contDiffOn_past (activatedPressure_smooth p hp) (activatedPressure_zero_germ p) : ContDiffOn ℝ ∞ (pastPressure p) pastDomain)))).contDiffAt
      ((SpacetimeEndpoint.openPast_isOpen 1).mem_nhds ⟨hz, mem_univ z.2⟩) : ContDiffAt ℝ ∞ (pastResidual u p) z).iteratedFDeriv_right (by exact_mod_cast (le_top : 1 + (n : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n (pastResidual u p)) z).differentiableAt (by simp)).hasFDerivAt
  simp [fderiv_iteratedFDeriv] at hd
  exact hd

end NavierStokes.PastExtension
