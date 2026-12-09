module

public import NavierStokes.PeriodicLocalization
public import NavierStokes.ResidualRegularity
public import NavierStokes.SolenoidalDiagonal
public import NavierStokes.TimeLocalization
public import NavierStokes.CylindricalResidual
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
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
public import Std.Data.DTreeMap.Internal.Balancing

@[expose] public section

/-!
# Spatial localization through actual Cartesian potentials

The fixed cutoff is a smooth function of `x₀² + x₁²` and `x₂`.  It is one
on an open cylinder containing the origin and has support strictly inside a
unit period cube.  We multiply the potential before taking any curl, and
periodize the resulting potential by the actual locally finite lattice sum.
The pressure is cut and periodized as a scalar.

The conclusions concern the spatial construction and the existing time
activation.  No terminal residual limit is assumed or asserted here.
-/

namespace NavierStokes.SpatialLocalization

noncomputable section

open ProblemStatement Set Filter
open AxisymmetricFields (projection)
open scoped ContDiff Topology

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- Squared distance to the symmetry axis, with no square-root singularity. -/
noncomputable def radialSquare (x : Space) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

theorem radialSquare_nonneg x : 0 ≤ radialSquare x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radialSquare_contDiff : ContDiff ℝ ∞ radialSquare :=
  ((projection 0).contDiff.pow 2).add ((projection 1).contDiff.pow 2)

/-- A globally smooth profile in squared radius and axial position. -/
noncomputable def cutoffProfile (p : ℝ × ℝ) : ℝ :=
  SmoothCutoffs.cutoff (16 * p.1) * SmoothCutoffs.cutoff (4 * p.2)

theorem cutoffProfile_contDiff : ContDiff ℝ ∞ cutoffProfile :=
  (SmoothCutoffs.cutoff_contDiff.comp (contDiff_const.mul contDiff_fst)).mul
    (SmoothCutoffs.cutoff_contDiff.comp (contDiff_const.mul contDiff_snd))

/-- The explicit spatial cutoff used in both the potential and the pressure. -/
noncomputable def spatialCutoff (x : Space) : ℝ :=
  cutoffProfile (radialSquare x, x 2)

theorem spatialCutoff_contDiff : ContDiff ℝ ∞ spatialCutoff :=
  cutoffProfile_contDiff.comp (radialSquare_contDiff.prodMk (projection 2).contDiff)

/-- The closed support cylinder has radius `1/4` and height `1/2`. -/
noncomputable def supportCylinder : Set Space :=
  {x | radialSquare x ≤ 1 / 16 ∧ |x 2| ≤ 1 / 4}

theorem isClosed_supportCylinder : IsClosed supportCylinder :=
  (isClosed_le radialSquare_contDiff.continuous continuous_const).inter
    (isClosed_le (projection 2).continuous.abs continuous_const)

theorem isCompact_supportCylinder : IsCompact supportCylinder := by
  convert! AxisymmetricFields.isCompact_cylinder (1 / 32) (1 / 4) using 1
  ext x
  simp only [supportCylinder, AxisymmetricFields.radialEnergy, radialSquare]
  constructor <;> intro hx <;> constructor
  · linarith [hx.1]
  · exact hx.2
  · linarith [hx.1]
  · exact hx.2

theorem spatialCutoff_support_subset : Function.support spatialCutoff ⊆ supportCylinder := by
  intro x hx
  have hA : SmoothCutoffs.cutoff (16 * radialSquare x) *
      SmoothCutoffs.cutoff (4 * x 2) ≠ 0 := hx
  have hr : 16 * radialSquare x < 1 := by grind [SmoothCutoffs.cutoff_zero_of_one_le, le_of_not_gt]
  have hz : |4 * x 2| < 1 := by grind [SmoothCutoffs.cutoff_zero_of_one_le_abs, le_of_not_gt]
  simp [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hz
  exact ⟨by linarith, by linarith⟩

theorem spatialCutoff_tsupport_subset : tsupport spatialCutoff ⊆ supportCylinder :=
  closure_minimal spatialCutoff_support_subset isClosed_supportCylinder

theorem supportCylinder_coordinate_bound {x} (hx : x ∈ supportCylinder)
    i : |x i| ≤ 1 / 4 := by
  have hr := hx.1
  change (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 16 at hr
  fin_cases i
  · change |x 0| ≤ 1 / 4
    have hs : |x 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      linarith [sq_nonneg (x 1)]
    nlinarith [abs_nonneg (x 0)]
  · change |x 1| ≤ 1 / 4
    have hs : |x 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      linarith [sq_nonneg (x 0)]
    nlinarith [abs_nonneg (x 1)]
  · exact hx.2

/-- An open cylinder on which the cutoff is identically one. -/
noncomputable def plateau : Set Space := {x | radialSquare x < 1 / 32 ∧ |x 2| < 1 / 8}

theorem zero_mem_plateau : (0 : Space) ∈ plateau := by
  norm_num [plateau, radialSquare]

theorem spatialCutoff_eventually_one {x} (hx : x ∈ plateau) :
    spatialCutoff =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [((isOpen_lt radialSquare_contDiff.continuous continuous_const).inter
      (isOpen_lt (projection 2).continuous.abs continuous_const) : IsOpen plateau).mem_nhds hx] with y hy
  exact (fun {x : Space} (hx : x ∈ plateau) ↦ show spatialCutoff x = 1 by
      simp [spatialCutoff, cutoffProfile, SmoothCutoffs.cutoff_one_of_abs_le (show |16 * radialSquare x| ≤ 1 / 2 by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (radialSquare_nonneg x))]
          linarith [hx.1]),
        SmoothCutoffs.cutoff_one_of_abs_le (show |4 * x 2| ≤ 1 / 2 by
            rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
            linarith [hx.2]), one_mul]) hy

theorem plateau_subset_innerCube : plateau ⊆ PeriodicLocalization.innerCube (1 / 4) := by
  intro x hx i
  have := supportCylinder_coordinate_bound (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ supportCylinder) i
  linarith

/-- Multiplication of the actual Cartesian potential, before any curl. -/
noncomputable def cutPotential (A : VelocityField) : VelocityField :=
  fun z => spatialCutoff z.2 • A z

noncomputable def cutPressure (p : PressureField) : PressureField :=
  fun z => spatialCutoff z.2 * p z

noncomputable def cutVelocity (A : VelocityField) : VelocityField :=
  SpatialCurl.spatialCurl (cutPotential A)

theorem cutPotential_supported A :
    PeriodicLocalization.SupportedInCube (1 / 4) (cutPotential A) := by
  intro z hz i
  exact supportCylinder_coordinate_bound (spatialCutoff_support_subset (show spatialCutoff z.2 ≠ 0 by
      intro h
      exact hz (by simp [cutPotential, h, zero_smul]))) i

theorem cutPressure_supported p :
    PeriodicLocalization.SupportedInCube (1 / 4) (cutPressure p) := by
  intro z hz i
  exact supportCylinder_coordinate_bound (spatialCutoff_support_subset (show spatialCutoff z.2 ≠ 0 by
      intro h
      exact hz (by simp [cutPressure, h, zero_mul]))) i

theorem cutVelocity_tsupport A t :
    tsupport (fun x => cutVelocity A (t, x)) ⊆ supportCylinder :=
  (SpatialCurl.tsupport_curl_cutoff_subset spatialCutoff (fun x => A (t, x))).trans
    spatialCutoff_tsupport_subset

/-- The actual lattice sum of the cut potential. -/
noncomputable def periodicPotential (A : VelocityField) : VelocityField :=
  PeriodicLocalization.periodize (cutPotential A)

noncomputable def periodicVelocity (A : VelocityField) : VelocityField :=
  SpatialCurl.spatialCurl (periodicPotential A)

noncomputable def periodicPressure (p : PressureField) : PressureField :=
  PeriodicLocalization.periodize (cutPressure p)

theorem periodicPotential_smoothOn {A : VelocityField} {times}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (periodicPotential A) (times ×ˢ (univ : Set Space)) :=
  PeriodicLocalization.contDiffOn_periodize (cutPotential_supported A)
    ((spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul hA)

theorem periodicVelocity_smoothOn {A : VelocityField} {times}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (periodicVelocity A) (times ×ˢ (univ : Set Space)) :=
  SpatialCurl.contDiffOn_spatialCurl (periodicPotential_smoothOn hA) (by simp)

theorem periodicPressure_smoothOn {p : PressureField} {times}
    (hp : ContDiffOn ℝ ∞ p (times ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ ∞ (periodicPressure p) (times ×ˢ (univ : Set Space)) :=
  PeriodicLocalization.contDiffOn_periodize (cutPressure_supported p)
    ((spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.mul hp)

theorem periodicVelocity_periodic A times :
    UnitSpatialPeriodsOn times (periodicVelocity A) := SpatialCurl.spatialCurl_periodic ((PeriodicLocalization.unitSpatialPeriodsOn_periodize (cutPotential A) times : UnitSpatialPeriodsOn times (periodicPotential A)))

theorem periodicPressure_periodic p times :
    UnitSpatialPeriodsOn times (periodicPressure p) :=
  PeriodicLocalization.unitSpatialPeriodsOn_periodize (cutPressure p) times

theorem periodicVelocity_divergence_free {A : VelocityField} {times}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set Space))) {t}
    (ht : t ∈ times) x : spatialDivergence (periodicVelocity A) t x = 0 :=
  SpatialCurl.spatialDivergence_spatialCurl_on
    ((periodicPotential_smoothOn hA).of_le (nat_le_infty 2)) ht x

/-- Throughout the central no-overlap cube, periodization agrees locally
with the actual cut field, including its cutoff derivative terms. -/
theorem periodicVelocity_eventuallyEq_cut A {z}
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicVelocity A =ᶠ[𝓝 z] cutVelocity A :=
  SolenoidalDiagonal.spatialCurl_eventuallyEq
    (PeriodicLocalization.periodize_eventuallyEq (cutPotential_supported A) hz)

theorem periodicPressure_eventuallyEq_cut p {z}
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicPressure p =ᶠ[𝓝 z] cutPressure p :=
  PeriodicLocalization.periodize_eventuallyEq (cutPressure_supported p) hz

theorem cutPotential_eventuallyEq A {z}
    (hz : z.2 ∈ plateau) : cutPotential A =ᶠ[𝓝 z] A := by
  have he := (spatialCutoff_eventually_one hz).comp_tendsto continuous_snd.continuousAt
  filter_upwards [he] with w hw
  change spatialCutoff w.2 = 1 at hw
  simp [cutPotential, hw, one_smul]

theorem cutPressure_eventuallyEq p {z}
    (hz : z.2 ∈ plateau) : cutPressure p =ᶠ[𝓝 z] p := by
  filter_upwards [((spatialCutoff_eventually_one hz).comp_tendsto continuous_snd.continuousAt)] with w hw
  change spatialCutoff w.2 = 1 at hw
  simp [cutPressure, hw, one_mul]

private theorem unbounded_of_origin_blowup {u}
    (hu : Tendsto (fun t => ‖u (t, 0)‖) (𝓝[<] 1) atTop) :
    SpeedUnboundedAtOne u := by
  intro M _ δ hδ
  have hA : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht, hMt, hlo⟩ := (hA.and ((hu.eventually (eventually_gt_atTop M) : ∀ᶠ t in 𝓝[<] (1 : ℝ), M < ‖u (t, 0)‖).and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (max_lt (by norm_num) (by linarith))) : Ioi (max 0 (1 - δ)) ∈ 𝓝[<] (1 : ℝ)))).exists
  exact ⟨t, 0, ⟨(le_max_left _ _).trans_lt hlo, ht⟩,
    (le_max_right _ _).trans_lt hlo, hMt⟩

end

end NavierStokes.SpatialLocalization
