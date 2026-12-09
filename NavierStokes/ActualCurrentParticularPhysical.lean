module

public import NavierStokes.ActualSignedPhysicalData
public import NavierStokes.ActualParticularCycleData
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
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
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import NavierStokes.ActualMeanPotentialRealization
public import NavierStokes.ActualParticularCoherence
public import NavierStokes.ActualParticularDynamics
public import NavierStokes.ActualWaveRegularityData
open Real

@[expose] public section

/-!
# Physical fields of the actual current-band particular solve

The copy solve in this file is evaluated at the current band.  The choice
of a polar angle depends only on the Cartesian point and is independent
of the band.  No regularity of a fixed-reference continuation is used.
-/

noncomputable section

namespace NavierStokes.ActualCurrentParticularPhysical

open Set Function Filter ProblemStatement HarmonicCalculus
open CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff BigOperators


abbrev Label (B N0 : ℕ) := ActualParticularStageControls.Label B N0
abbrev Native := PhysicalParticularWave.WaveSpace

variable {B N0 : ℕ}

/-- The literal current solve, with the canonical geometry already fixed. -/
noncomputable def copyData (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) :=
  (ActualParticularStageControls.canonicalParameters l).copyData
    (ActualParticularStageControls.assembly x l).context
    (ActualParticularStageControls.assembly x l).state
    (ActualParticularStageControls.assembly x l).carrierBlock
    (ActualParticularStageControls.assembly x l).gaussianInput
    (ActualParticularStageControls.assembly x l).aliasInput j

theorem copyData_eq_actual (x : CycleState (Label B N0)) l j
    (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) :
    copyData x l j = ActualParticularCoherence.copyData x l j := by
  unfold copyData ActualParticularCoherence.copyData
  rw [ActualParticularStageControls.parameters_eq_canonical x l hf]

/-- The current common coefficient includes every localized copy cutoff. -/
noncomputable def nativePotential (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ComplexVector :=
  (copyData x l j).common.curlPotential
    (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
    (ActualParticularStageControls.directions (B := B)) n

noncomputable def nativePressure (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ℂ :=
  mode ((copyData x l j).background.frequency n)
    ((copyData x l j).background.phase n) ((copyData x l j).common.pressure n)

/-- A pointwise polar angle choice.  Its apparent cuts disappear from
periodic physical fields by the chart-agreement theorem below. -/
noncomputable def angle (w : SpaceTime) : ℝ :=
  (PolarCharts.localChart
    (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
      (PhysicalGraphBounds.radialProjection w))
    (PhysicalGraphBounds.radialProjection w)).2

noncomputable def cylinderPoint (w : SpaceTime) : SpaceTime :=
  (w.1, AxisymmetricResidual.pack
    (PolarCharts.radius (PhysicalGraphBounds.radialProjection w)) (angle w) (w.2 2))

/-- This is a current-band map; it does not use the reference band of a label. -/
noncomputable def nativePoint (n : ℕ) (w : SpaceTime) : Native :=
  PhysicalParticularWave.nativeMap ActualPrimary.h
    (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n)
    (cylinderPoint w)

noncomputable def cylindricalPotential (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (z : SpaceTime) : ComplexVector :=
  (ChartScales.Q n) ^ (-ActualPrimary.h) •
    nativePotential x l j n
      (PhysicalParticularWave.nativeMap ActualPrimary.h
        (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z)

noncomputable def cylindricalPressure (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (z : SpaceTime) : ℝ :=
  (ChartScales.Q n) ^ (-2 * CoordinateAlgebra.A ActualPrimary.h) *
    (nativePressure x l j n
      (PhysicalParticularWave.nativeMap ActualPrimary.h
        (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z)).re

/-- A single actual harmonic, in Cartesian coordinates. -/
noncomputable def localPotentialMode (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (w : SpaceTime) : Space :=
  PhysicalCurlCovariance.realVector
    (CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w)
      (cylindricalPotential x l j n (cylinderPoint w)))

noncomputable def localPressureMode (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (w : SpaceTime) : ℝ :=
  cylindricalPressure x l j n (cylinderPoint w)

/-- The actual finite active-label and nonzero-harmonic sum at band `n`. -/
noncomputable def localPotential (x : CycleState (Label B N0)) (n : ℕ) : VelocityField :=
  fun w => ∑ l ∈ x.coefficients.labels n,
    ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      localPotentialMode x l j n w

noncomputable def localPressure (x : CycleState (Label B N0)) (n : ℕ) : PressureField :=
  fun w => ∑ l ∈ x.coefficients.labels n,
    ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      localPressureMode x l j n w

theorem nativePotential_eq x (l : Label B N0)
    j n :
    nativePotential x l j n = CurlClassBounds.vectorPotential
      ((copyData x l j).background.frequency n) ((copyData x l j).background.radius n)
      ((ActualParticularStageControls.directions (B := B)).radialField n)
      (fun _ => (ActualParticularStageControls.directions (B := B)).angular)
      ((ActualParticularStageControls.directions (B := B)).axialField
        (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
      ((copyData x l j).background.phase n) ((copyData x l j).common.amplitude n) := rfl

theorem localPotentialMode_eq x (l : Label B N0)
    j n w :
    localPotentialMode x l j n w =
      (ChartScales.Q n) ^ (-ActualPrimary.h) •
        PhysicalCurlCovariance.realVector
          (CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w)
            (nativePotential x l j n (nativePoint n w))) := by
  ext i
  fin_cases i <;> simp [localPotentialMode, cylindricalPotential, nativePoint,
    Complex.real_smul]

/-! ## The polar angle is only a coordinate choice -/

theorem chosenChart_valid {w}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) :
    PhysicalGraphBounds.radialProjection w ∈ PolarCharts.chartDomain
      ‖PhysicalGraphBounds.radialProjection w‖
      (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
        (PhysicalGraphBounds.radialProjection w)) := by
  apply PhysicalWaveSum.chooseChart_valid (b := ‖PhysicalGraphBounds.radialProjection w‖)
    (norm_pos_iff.2 hw)
  refine ⟨by simp, ?_⟩
  change ‖PhysicalGraphBounds.radialProjection w‖ ≤ ‖PhysicalGraphBounds.radialProjection w‖
  exact le_rfl

theorem periodic_eq_of_cos_sin {E} {f : ℝ → E}
    (hf : Periodic f (2 * Real.pi)) {a b}
    (hc : cos a = cos b) (hs : sin a = sin b) : f a = f b := by
  obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hc hs)
  rw [(show a = b + (k : ℝ) * (2 * Real.pi) by linarith [hk])]
  exact hf.int_mul k b

theorem periodic_cylinderPoint_eq_chart {E} {f : SpaceTime → E}
    (hf : ∀ t r z, Periodic
      (fun θ => f (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi))
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i) :
    f (cylinderPoint w) = f (PhysicalCurlCovariance.polarCoordinates a i w) := by
  obtain ⟨hc,hs⟩ : cos (angle w) = cos (PhysicalCurlCovariance.polarInput a i w).2 ∧
      sin (angle w) = sin (PhysicalCurlCovariance.polarInput a i w).2 := by
    have hr := ActualSignedPhysicalData.chart_radius_pos ha i hw
    have he := ((fun {w : SpaceTime} (hw : PhysicalGraphBounds.radialProjection w ≠ 0) ↦ show PolarCharts.polar (PolarCharts.radius (PhysicalGraphBounds.radialProjection w), angle w) =
          PhysicalGraphBounds.radialProjection w by
        simpa only [PolarCharts.localChart_apply, angle] using PolarCharts.polar_localChart _ (lt_trans (by positivity : 0 < ‖PhysicalGraphBounds.radialProjection w‖ / 4) (chosenChart_valid hw) : 0 < (PolarCharts.rotate
            (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
              (PhysicalGraphBounds.radialProjection w)) (PhysicalGraphBounds.radialProjection w)).1)) (show PhysicalGraphBounds.radialProjection w ≠ 0 by
            intro hz
            simp only [hz, PolarCharts.radius, Prod.fst_zero, Prod.snd_zero,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_zero] at hr
            exact (lt_irrefl 0) hr)).trans (PolarCharts.polar_chart ha i hw).symm
    rw [show PolarCharts.chart a i (PhysicalGraphBounds.radialProjection w) =
        (PolarCharts.radius (PhysicalGraphBounds.radialProjection w),
          (PhysicalCurlCovariance.polarInput a i w).2) by
        apply Prod.ext
        · exact ActualSignedPhysicalData.chart_radius ha i hw
        · rfl] at he
    exact ⟨mul_left_cancel₀ hr.ne' (congrArg Prod.fst he), mul_left_cancel₀ hr.ne' (congrArg Prod.snd he)⟩
  change f (cylinderPoint w) =
    f (w.1, AxisymmetricResidual.pack
      (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection w)).1
      (PhysicalCurlCovariance.polarInput a i w).2 (w.2 2))
  rw [ActualSignedPhysicalData.chart_radius ha i hw]
  exact (periodic_eq_of_cos_sin
      (hf w.1 (PolarCharts.radius (PhysicalGraphBounds.radialProjection w)) (w.2 2)) hc hs)

/-! ## The actual current coefficients have integer angular frequency -/

theorem cylindricalPotential_periodic (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n)
    n t r z : Periodic
      (fun θ => cylindricalPotential x l j n (t, AxisymmetricResidual.pack r θ z))
      (2 * Real.pi) := by
  intro θ
  dsimp
  unfold cylindricalPotential
  rw [← PhysicalParticularWave.angle_translate_pack, PhysicalParticularWave.nativeMap_add_angle]
  exact congrArg (fun v =>
    (ChartScales.Q n) ^ (-ActualPrimary.h) • v)
    ((fun z ↦ show nativePotential x l j n (z + (2 * Real.pi) •
   (ActualParticularStageControls.directions (B := B)).angular) = nativePotential x l j n z by
        rw [nativePotential_eq, copyData_eq_actual x l j hf]
        have hA := ActualParticularDynamics.native_angular x l j n (0,0)
        have hK : (x.coefficients.blocks l).frequency n ≠ 0 := by
          rw [hf n]
          exact (Scaling.carrier_frequency_pos
            (ChartScales.epsilon_pos ActualPrimary.h n)).ne'
        apply PhysicalCurlCovariance.vectorPotential_fullTurn
          (j * (x.coefficients.blocks l).angularFrequency n) hA.radius hA.radial_field
          (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _)
          (ParticularWaveAssembly.actualCarrier_affine
            (ActualParticularStageControls.parameters x l).background
            (ActualParticularStageControls.assembly x l).carrierBlock j n) ((ActualParticularDynamics.data x l j).common_amplitude_invariant
                (ActualParticularStageControls.directions (B := B)).angular
                (fun m k => (ActualParticularDynamics.native_angular x l j m k).cutoff)
                (fun m k => (ActualParticularDynamics.native_angular x l j m k).amplitude) n)
        change ((j : ℝ) * (x.coefficients.blocks l).frequency n) *
          ((x.coefficients.blocks l).angularFrequency n / (x.coefficients.blocks l).frequency n) = _
        push_cast
        field_simp) _)

theorem cylindricalPressure_periodic (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n)
    n t r z : Periodic
      (fun θ => cylindricalPressure x l j n (t, AxisymmetricResidual.pack r θ z))
      (2 * Real.pi) := by
  intro θ
  dsimp
  unfold cylindricalPressure
  rw [← PhysicalParticularWave.angle_translate_pack, PhysicalParticularWave.nativeMap_add_angle]
  exact congrArg (fun v =>
    (ChartScales.Q n) ^ (-2 * CoordinateAlgebra.A ActualPrimary.h) * v.re)
    ((fun z ↦ show nativePressure x l j n (z + (2 * Real.pi) •
   (ActualParticularStageControls.directions (B := B)).angular) = nativePressure x l j n z by
        unfold nativePressure
        rw [copyData_eq_actual x l j hf]
        change mode ((j : ℝ) * (x.coefficients.blocks l).frequency n) _ _ _ = _
        have hp' : CopyAngularInvariance.Invariant
            (ActualParticularStageControls.directions (B := B)).angular
            ((ActualParticularCoherence.copyData x l j).common.pressure n) := (ActualParticularDynamics.common_pressure_invariant x l j n)
        have hΦ' : CopyAngularInvariance.AffinePhase
            (ActualParticularStageControls.directions (B := B)).angular
            (((x.coefficients.blocks l).angularFrequency n : ℝ) / (x.coefficients.blocks l).frequency n)
            ((ActualParticularCoherence.copyData x l j).background.phase n) := (ParticularWaveAssembly.actualCarrier_affine
                (ActualParticularStageControls.parameters x l).background
                (ActualParticularStageControls.assembly x l).carrierBlock j n)
        rw [CopyAngularInvariance.mode_translate hp' hΦ']
        rw [(show phaseFactor ((j : ℝ) * (x.coefficients.blocks l).frequency n) *
            ((((x.coefficients.blocks l).angularFrequency n : ℝ) /
              (x.coefficients.blocks l).frequency n * (2 * Real.pi) : ℝ) : ℂ) =
            ((j * (x.coefficients.blocks l).angularFrequency n : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) by
            unfold phaseFactor
            push_cast
            field_simp [Complex.ofReal_ne_zero.2 (show (x.coefficients.blocks l).frequency n ≠ 0 by
                rw [hf n]
                exact (Scaling.carrier_frequency_pos
                  (ChartScales.epsilon_pos ActualPrimary.h n)).ne')]), Complex.exp_int_mul_two_pi_mul_I, one_mul]
        rfl) _)

theorem localPotentialMode_eq_chart (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i) :
    localPotentialMode x l j n w =
      PhysicalCurlCovariance.cartesianPotential a i (cylindricalPotential x l j n) w := by
  unfold localPotentialMode
  rw [periodic_cylinderPoint_eq_chart (cylindricalPotential_periodic x l j hf n) ha i hw,
    (fun {a : ℝ} ha i
      {w : SpaceTime} (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i)
      v ↦ show PhysicalCurlCovariance.realVector
        (CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w) v) =
      CylindricalResidual.frame (PhysicalCurlCovariance.polarInput a i w).2
        (PhysicalCurlCovariance.realVector v) by
        ext k
        rw [PhysicalCurlCovariance.realVector_apply, ActualSignedPhysicalData.cartesian_rotation]
        exact ActualSignedPhysicalData.rotateCoefficient_chart_re ha i hw v k) ha i hw]
  rfl

theorem localPressureMode_eq_chart (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i) :
    localPressureMode x l j n w = cylindricalPressure x l j n
      (PhysicalCurlCovariance.polarCoordinates a i w) :=
  periodic_cylinderPoint_eq_chart (cylindricalPressure_periodic x l j hf n) ha i hw

theorem localPotentialMode_germ_chart (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i) :
    localPotentialMode x l j n =ᶠ[𝓝 w]
      PhysicalCurlCovariance.cartesianPotential a i (cylindricalPotential x l j n) := by
  filter_upwards [(ActualMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hw] with y hy
  exact localPotentialMode_eq_chart x l j hf n ha i hy

theorem localPressureMode_germ_chart (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i) :
    localPressureMode x l j n =ᶠ[𝓝 w] fun v =>
      cylindricalPressure x l j n (PhysicalCurlCovariance.polarCoordinates a i v) := by
  filter_upwards [(ActualMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hw] with y hy
  exact localPressureMode_eq_chart x l j hf n ha i hy

/-! ## Native smoothness and its exact physical transport -/

noncomputable def nativeDomain : Set Native :=
  ActualWaveRegularity.nativeDomain ActualWaveRegularity.particularChart
    ActualPrimary.standardRegion

theorem nativeDomain_open : IsOpen nativeDomain :=
  ActualWaveRegularity.nativeDomain_open ActualWaveRegularity.particularChart
    ActualPrimary.standardRegion

/-- The endpoint condition concerns actual Volterra output values.  The
source-continuity and path lemmas provide it for the constructed cycle. -/
def RawBoundaryZero (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) : Prop :=
  ∀ n z, z ∈ nativeDomain →
    ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
        (PrimaryTargetBounds.rightRadius ActualPrimary.nominal) →
    (copyData x l j).common.amplitude n z = 0 ∧ (copyData x l j).common.pressure n z = 0

theorem nativeMap_contDiffAt n {z} (hr : 0 < z.2 0) :
    ContDiffAt ℝ ∞ (PhysicalParticularWave.nativeMap ActualPrimary.h
      (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n)) z := by
  apply PhysicalParticularWave.waveEquiv.contDiff.contDiffAt.comp
  exact (PhysicalResidualBridge.commonGraph (ChartScales.Q n) ActualPrimary.h
    (CommonWindow.index ActualPrimary.h n)).map_smoothAt
      (mul_pos (rpow_pos_of_pos (ChartScales.Q_pos n) _) hr).ne'

theorem cylindricalPotential_contDiffAt_of_native x
    (l : Label B N0) j n {z} (hr : 0 < z.2 0)
    (hP : ContDiffAt ℝ ∞ (nativePotential x l j n)
      (PhysicalParticularWave.nativeMap ActualPrimary.h
        (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z)) :
    ContDiffAt ℝ ∞ (cylindricalPotential x l j n) z :=
  (hP.comp z (nativeMap_contDiffAt n hr)).const_smul _

theorem cylindricalPressure_contDiffAt_of_native x
    (l : Label B N0) j n {z} (hr : 0 < z.2 0)
    (hP : ContDiffAt ℝ ∞ (fun v => (nativePressure x l j n v).re)
      (PhysicalParticularWave.nativeMap ActualPrimary.h
        (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z)) :
    ContDiffAt ℝ ∞ (cylindricalPressure x l j n) z :=
  contDiffAt_const.mul (hP.comp z (nativeMap_contDiffAt n hr))

theorem localPotentialMode_contDiffAt_of_native (x : CycleState (Label B N0))
    l j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier ActualPrimary.h n) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hP : ContDiffAt ℝ ∞ (nativePotential x l j n)
      (PhysicalParticularWave.nativeMap ActualPrimary.h
        (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n)
        (PhysicalCurlCovariance.polarCoordinates a i w))) :
    ContDiffAt ℝ ∞ (localPotentialMode x l j n) w := by
  have hz := ActualMeanPotentialRealization.polarCoordinates_valid ha i hw
  exact (PhysicalCurlCovariance.cartesianPotential_smoothAt ha i
    (cylindricalPotential_contDiffAt_of_native x l j n hz.1 hP)).congr_of_eventuallyEq
      (localPotentialMode_germ_chart x l j hf n ha i hw)

theorem copyData_phase {x : CycleState (Label B N0)}
    (hx : ActualParticularStageControls.PreservesCarriers x) l j :
    (copyData x l j).background.phase = (ActualParticularStageControls.background l).phase := by
  rw [copyData_eq_actual x l j (ActualParticularStageControls.preserves_frequency hx l)]
  exact ActualParticularDynamics.data_phase hx l j

theorem nativeMap_polar_mem_iff n a i w :
    PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
      (CommonWindow.index ActualPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates a i w) ∈ nativeDomain ↔
    nativePoint n w ∈ nativeDomain := by
  change ((PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
      (CommonWindow.index ActualPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates a i w)).1.1.2 ∈
      ActualPrimary.standardRegion.carrier ∧ True) ↔
    ((nativePoint n w).1.1.2 ∈ ActualPrimary.standardRegion.carrier ∧ True)
  simp [PhysicalParticularWave.nativeMap, PhysicalParticularWave.waveEquiv_apply,
    PhysicalResidualBridge.ScaledGraph.map, PhysicalCurlCovariance.polarCoordinates,
    AxisymmetricResidual.pack_two, nativePoint, cylinderPoint]

/-! The literal cycle input discharges the raw endpoint condition. -/

theorem rawBoundaryZero_of_invariant {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x) (l : ActualInitialization.Index B N0) j :
    RawBoundaryZero (ActualCycleParameters.particularState x) (l.2,l.1) j := by
  intro n z hz hr
  rw [(fun x
      l j ↦ (rfl : copyData (ActualCycleParameters.particularState x) (l.2,l.1) j =
        ActualParticularCycleData.nativeData x l j))]
  exact ActualParticularCycleData.native_common_boundary H l j n hz hr

theorem native_smooth_of_invariant {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (l : ActualInitialization.Index B N0) j (hj : j ≠ 0) n :
    ContDiffOn ℝ ∞ (nativePotential (ActualCycleParameters.particularState x) (l.2,l.1) j n)
      nativeDomain ∧
    ContDiffOn ℝ ∞ (fun z => (nativePressure (ActualCycleParameters.particularState x)
      (l.2,l.1) j n z).re) nativeDomain := by
  have hp : (copyData (ActualCycleParameters.particularState x) (l.2,l.1) j).background.phase =
      (ActualParticularStageControls.background (l.2,l.1)).phase :=
    ActualParticularCycleData.native_phase H l j
  exact ⟨(fun x l
      j (hA : (copyData x l j).background.phase =
        (ActualParticularStageControls.background l).phase) {α : ℝ}
      (ha : WeightedClasses.MemClass ActualWaveRegularityData.particularFullStrip
        (fun _ z => sqrt (ActualWaveRegularityData.particularFullStrip.zeta z)) α
        (copyData x l j).common.amplitude)
      (hz : RawBoundaryZero x l j) n ↦ show ContDiffOn ℝ ∞ (nativePotential x l j n) nativeDomain by
      have hB := fun m z hm hr => (hz m z hm hr).1
      apply ActualWaveRegularityData.particular_smooth_of_positive_or_zero
      · apply contDiffOn_pi.2
        intro i
        exact contDiffOn_mode _ (ActualWaveRegularityData.particular_phase_smooth l
            (ActualParticularStageControls.assembly x l).context
            (ActualParticularStageControls.assembly x l).state
            (ActualParticularStageControls.assembly x l).carrierBlock
            (ActualParticularStageControls.assembly x l).gaussianInput
            (ActualParticularStageControls.assembly x l).aliasInput j hA n)
          (contDiffOn_pi.1 (((ActualWaveRegularityData.particular_normal_smooth l
              (ActualParticularStageControls.assembly x l).context
              (ActualParticularStageControls.assembly x l).state
              (ActualParticularStageControls.assembly x l).carrierBlock
              (ActualParticularStageControls.assembly x l).gaussianInput
              (ActualParticularStageControls.assembly x l).aliasInput j hA ha hB n).mono (fun _ hx => hx.1)).const_smul
            (CurlClassBounds.inverseCarrier ((copyData x l j).background.frequency n))) i)
      · intro z hm hr
        filter_upwards [ActualWaveRegularityData.particular_zero_germ _ hB n hm (show ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm z) ∉
            Icc (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
              (PrimaryTargetBounds.rightRadius ActualPrimary.nominal) by
            intro hi
            exact (not_lt_of_ge (ActualWaveRegularityData.radius_nonpos hm hr))
              ((PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal).trans_le hi.1))] with y hy
        rw [nativePotential_eq]
        ext i
        simp [CurlClassBounds.vectorPotential, vectorMode, mode, CurlClassBounds.coefficient,
          hy, PeriodizedWaveBounds.normalCoefficient_zero, smul_zero, Pi.zero_apply, zero_mul]) _ _ j hp
      (ActualParticularCycleData.native_raw_class H hN l j hj)
      (rawBoundaryZero_of_invariant H l j) n,
    (fun x l
      j (hA : (copyData x l j).background.phase =
        (ActualParticularStageControls.background l).phase) {β : ℝ}
      (hp : WeightedClasses.MemClass ActualWaveRegularityData.particularFullStrip
        (fun _ z => sqrt (ActualWaveRegularityData.particularFullStrip.zeta z)) β
        (copyData x l j).common.pressure)
      (hz : RawBoundaryZero x l j) n ↦ show ContDiffOn ℝ ∞ (fun z => (nativePressure x l j n z).re) nativeDomain by
        have he := (ActualWaveRegularityData.particular_mode_pressure_smooth l
            (ActualParticularStageControls.assembly x l).context
            (ActualParticularStageControls.assembly x l).state
            (ActualParticularStageControls.assembly x l).carrierBlock
            (ActualParticularStageControls.assembly x l).gaussianInput
            (ActualParticularStageControls.assembly x l).aliasInput j hA hp
            (fun m z hm hr => (hz m z hm hr).2) n).comp ActualWaveRegularity.particularChart.symm.contDiff.contDiffOn
          (fun _ hx => hx)
        simp [comp_def, LinearIsometryEquiv.apply_symm_apply] at he
        exact he) _ _ j hp
      (ActualParticularCycleData.native_pressure_class H hN l j hj)
      (rawBoundaryZero_of_invariant H l j) n⟩

theorem localModes_contDiffAt_of_invariant
    {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (l : ActualInitialization.Index B N0) j (hj : j ≠ 0) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hm : nativePoint n w ∈ nativeDomain) :
    ContDiffAt ℝ ∞ (localPotentialMode (ActualCycleParameters.particularState x) (l.2,l.1) j n) w ∧
    ContDiffAt ℝ ∞ (localPressureMode (ActualCycleParameters.particularState x) (l.2,l.1) j n) w := by
  have hh := native_smooth_of_invariant H hN l j hj n
  have hm' := (nativeMap_polar_mem_iff n a i w).2 hm
  have hf := ActualParticularDynamics.carrier_frequency (ActualParticularCycleData.preservesCarriers H)
    (l.2,l.1)
  exact ⟨localPotentialMode_contDiffAt_of_native _ _ j hf n ha i hw
      (hh.1.contDiffAt (nativeDomain_open.mem_nhds hm')),
    (fun (x : CycleState (Label B N0))
      l j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
        ChartScales.carrier ActualPrimary.h n) n
      {a : ℝ} (ha : 0 < a) i {w : SpaceTime}
      (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i)
      (hP : ContDiffAt ℝ ∞ (fun v => (nativePressure x l j n v).re)
        (PhysicalParticularWave.nativeMap ActualPrimary.h
          (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n)
          (PhysicalCurlCovariance.polarCoordinates a i w))) ↦ show ContDiffAt ℝ ∞ (localPressureMode x l j n) w by
        exact ((cylindricalPressure_contDiffAt_of_native x l j n (ActualMeanPotentialRealization.polarCoordinates_valid ha i hw).1 hP).comp w
          (PhysicalCurlCovariance.polarCoordinates_smooth ha i).contDiffAt).congr_of_eventuallyEq
            (localPressureMode_germ_chart x l j hf n ha i hw)) _ _ j hf n ha i hw
      (hh.2.contDiffAt (nativeDomain_open.mem_nhds hm'))⟩

theorem localFields_contDiffAt_of_invariant
    {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0) n
    {a} (ha : 0 < a) i {w}
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a i)
    (hm : nativePoint n w ∈ nativeDomain) :
    ContDiffAt ℝ ∞ (localPotential (ActualCycleParameters.particularState x) n) w ∧
    ContDiffAt ℝ ∞ (localPressure (ActualCycleParameters.particularState x) n) w := by
  constructor <;> apply ContDiffAt.sum <;> intro l hl <;> apply ContDiffAt.sum <;> intro j hj
  · exact (localModes_contDiffAt_of_invariant H hN (l.2,l.1) j
            ((ParticularWaveAssembly.mem_modes _ _).1 hj).1 n ha i hw hm).1
  · exact (localModes_contDiffAt_of_invariant H hN (l.2,l.1) j
            ((ParticularWaveAssembly.mem_modes _ _).1 hj).1 n ha i hw hm).2

/-! ## The complete corrected coefficient is the actual native curl -/

noncomputable def nativeVelocity (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ComplexVector :=
  vectorMode ((copyData x l j).background.frequency n) ((copyData x l j).background.phase n)
    (((copyData x l j).commonCorrected
      (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
      (ActualParticularStageControls.directions (B := B))).amplitude n)

theorem nativeStrip_mem {z} (hz : z ∈ nativeDomain)
    (hr : ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm z) ∈
      Ioo (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
        (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)) :
    z ∈ (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip).domain := by
  change ActualWaveRegularity.particularChart.symm z ∈ ActualSignedStageControls.fullStrip.domain
  rw [ActualWaveRegularityData.strip_domain_eq]
  exact ⟨hz,hr⟩

theorem native_normal_ne {x : CycleState (Label B N0)}
    (hx : ActualParticularStageControls.PreservesCarriers x) l j n
    {z : Native} (hz : z ∈ ActualWaveRegularityData.particularPositive) :
    (copyData x l j).background.normal
      (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
      (ActualParticularStageControls.directions (B := B)) n z ≠ 0 := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  rw [copyData_phase hx l j]
  change (ActualParticularStageControls.background l).normal
    ActualWaveRegularityData.particularFullStrip
    (ActualParticularStageControls.directions (B := B)) n z ≠ 0
  rw [ActualWaveRegularityData.particular_native_normal l n hz]
  exact ActualPrimaryCoherence.piece_normal_ne ActualPrimary.standardRegion
    l.1 l.2 n hz.2

attribute [local simp] normalDot

/-- The actual native curl identity includes the radial faces: zero raw
values there give tangency, while the weighted extension supplies the
actual derivatives of the normal coefficient. -/
theorem nativePotential_curl_of_invariant
    {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (l : ActualInitialization.Index B N0) j (hj : j ≠ 0) n
    {z : Native} (hz : z ∈ ActualWaveRegularityData.particularPositive) :
    CurlClassBounds.cylindricalCurl
      ((copyData (ActualCycleParameters.particularState x) (l.2,l.1) j).background.radius n)
      ((ActualParticularStageControls.directions (B := B)).radialField n)
      (fun _ => (ActualParticularStageControls.directions (B := B)).angular)
      ((ActualParticularStageControls.directions (B := B)).axialField
        (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
      (nativePotential (ActualCycleParameters.particularState x) (l.2,l.1) j n) z =
    nativeVelocity (ActualCycleParameters.particularState x) (l.2,l.1) j n z := by
  let y := ActualCycleParameters.particularState x
  have hx : ActualParticularStageControls.PreservesCarriers y :=
    ActualParticularCycleData.preservesCarriers H
  have hA := copyData_phase hx (l.2,l.1) j
  have hB := fun m w hm hr =>
    (rawBoundaryZero_of_invariant H l j m w hm hr).1
  exact ClosedNativeWaveIdentities.cylindricalCurl_vectorPotential_of_differentiable _ _ _ _ (show (copyData y (l.2,l.1) j).background.frequency n ≠ 0 by
      rw [copyData_eq_actual y (l.2,l.1) j (ActualParticularStageControls.preserves_frequency hx _)]
      exact ActualParticularDynamics.frequency_ne hx (l.2,l.1) j hj n)
    (((ActualWaveRegularityData.particular_phase_smooth (l.2,l.1)
        (ActualParticularStageControls.assembly y (l.2,l.1)).context
        (ActualParticularStageControls.assembly y (l.2,l.1)).state
        (ActualParticularStageControls.assembly y (l.2,l.1)).carrierBlock
        (ActualParticularStageControls.assembly y (l.2,l.1)).gaussianInput
        (ActualParticularStageControls.assembly y (l.2,l.1)).aliasInput j hA n).contDiffAt (ActualWaveRegularityData.particularPositive_open.mem_nhds hz)).differentiableAt
      (by simp))
    (fun i => (contDiffAt_pi.1 ((ActualWaveRegularityData.particular_normal_smooth (l.2,l.1)
        (ActualParticularStageControls.assembly y (l.2,l.1)).context
        (ActualParticularStageControls.assembly y (l.2,l.1)).state
        (ActualParticularStageControls.assembly y (l.2,l.1)).carrierBlock
        (ActualParticularStageControls.assembly y (l.2,l.1)).gaussianInput
        (ActualParticularStageControls.assembly y (l.2,l.1)).aliasInput j hA
        (ActualParticularCycleData.native_raw_class H hN l j hj) hB n).contDiffAt (nativeDomain_open.mem_nhds hz.1)) i).differentiableAt
      (by simp))
    (native_normal_ne hx (l.2,l.1) j n hz) (show normalDot ((copyData y (l.2,l.1) j).background.normal
      (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
      (ActualParticularStageControls.directions (B := B)) n z)
      ((copyData y (l.2,l.1) j).common.amplitude n z) = 0 by
        by_cases hr : ActualWaveRegularityData.radius (ActualWaveRegularity.particularChart.symm z) ∈
            Ioo (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
              (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)
        · exact (fun x
          hx
          (hs : ActualParticularStageControls.InputSupport x)
          hN
          {α : ℝ} j (hj : j ≠ 0)
          (H : LabelSumBounds.UniformWaveClass
            (CommonCoverClass.sourceStrip (ActualParticularControl.angleStrip ActualParticularStageControls.slowStrip))
            ActualParticularStageControls.nativeEnvelope α (ActualParticularStageControls.currentSource x j))
          l n {z : Native}
          (hz : z ∈ (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip).domain) ↦ show normalDot ((copyData x l j).background.normal
              (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
              (ActualParticularStageControls.directions (B := B)) n z)
            ((copyData x l j).common.amplitude n z) = 0 by
            rw [copyData_eq_actual x l j (ActualParticularStageControls.preserves_frequency hx l)]
            let S := ActualParticularDynamics.supportData x hs hN l j
            change normalDot ((ActualParticularDynamics.data x l j).background.normal
                (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip)
                (ActualParticularStageControls.directions (B := B)) n z)
              ((ActualParticularDynamics.data x l j).common.amplitude n z) = 0
            by_cases he : ∃ k, z ∈ S.cells.carrier n k
            · obtain ⟨k,hk⟩ := he
              rw [((ActualParticularDynamics.data x l j).common_amplitude_germ
                S.cells S.cutoff_support n hk).eq_of_nhds]
              rcases S.localized_alternative hz hk with hc | ⟨ha,_⟩
              · have ht := (ActualParticularDynamics.native_tangency_germ hx j hj H l n k hc).eq_of_nhds
                change normalDot _ ((ActualParticularDynamics.data x l j).cutoff n k z •
                  (ActualParticularDynamics.data x l j).amplitude n k z) = 0
                rw [(fun N a (c : ℝ) ↦ show normalDot N (c • a) = (c : ℂ) * normalDot N a by
                    simp [normalDot, Pi.smul_apply, Complex.real_smul]
                    ring), ht, mul_zero]
              · rw [ha.eq_of_nhds]
                simp
            · rw [((ActualParticularDynamics.data x l j).common_zero_germs
                S.cells S.cutoff_support (not_exists.1 he)).1.eq_of_nhds]
              simp) y hx (ActualParticularCycleData.native_inputSupport H) hN
            j hj (ActualParticularCycleData.native_source_class H j hj) (l.2,l.1) n
            (nativeStrip_mem hz.1 hr)
        · rw [hB n z hz.1 hr]
          simp)

/-! ## Curl in genuine Cartesian coordinates -/

theorem localPotentialMode_curl_of_invariant
    {x : CycleState (ActualInitialization.Index B N0)} {σ}
    (H : ActualParticularCycleData.Invariant σ x)
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (l : ActualInitialization.Index B N0) j (hj : j ≠ 0) n
    {a} (ha : 0 < a) i {z}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a i)
    (hm : PhysicalParticularWave.nativeMap ActualPrimary.h
      (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z ∈ nativeDomain)
    k :
    CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl
        (localPotentialMode (ActualCycleParameters.particularState x) (l.2,l.1) j n)
        (z.1, CylindricalResidual.chart z.2)) k =
    (ChartScales.Q n) ^ (-CoordinateAlgebra.A ActualPrimary.h) *
      (nativeVelocity (ActualCycleParameters.particularState x) (l.2,l.1) j n
        (PhysicalParticularWave.nativeMap ActualPrimary.h
          (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z) k).re := by
  have hh := (fun (x : CycleState (Label B N0)) l
      j (hf : ∀ n, (x.coefficients.blocks l).frequency n =
        ChartScales.carrier ActualPrimary.h n) n
      {a : ℝ} (ha : 0 < a) i {z : SpaceTime}
      (hz : z ∈ PhysicalCurlCovariance.validCylindrical a i)
      (hP : ContDiffAt ℝ ∞ (nativePotential x l j n)
        (PhysicalParticularWave.nativeMap ActualPrimary.h
          (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z))
      k ↦ show CylindricalResidual.frame (-(z.2 1))
        (SpatialCurl.spatialCurl (localPotentialMode x l j n) (z.1, CylindricalResidual.chart z.2)) k =
      (ChartScales.Q n) ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        (CurlClassBounds.cylindricalCurl ((copyData x l j).background.radius n)
          ((ActualParticularStageControls.directions (B := B)).radialField n)
          (fun _ => (ActualParticularStageControls.directions (B := B)).angular)
          ((ActualParticularStageControls.directions (B := B)).axialField
            (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
          (nativePotential x l j n)
          (PhysicalParticularWave.nativeMap ActualPrimary.h
            (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z) k).re by
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) ActualPrimary.h
        (CommonWindow.index ActualPrimary.h n)
      have hr : (fun w => localPotentialMode x l j n (w.1, CylindricalResidual.chart w.2)) =ᶠ[𝓝 z]
      (fun w => CylindricalResidual.frame (w.2 1)
        (PhysicalCurlCovariance.realVector (cylindricalPotential x l j n w))) := ((localPotentialMode_germ_chart x l j hf n ha i (show (z.1, CylindricalResidual.chart z.2) ∈
              ActualMeanPotentialRealization.cartesianDomain a i by
              simpa [ActualMeanPotentialRealization.cartesianDomain, PhysicalGraphBounds.radialProjection_apply,
                CylindricalResidual.chart, PolarCharts.polar] using hz.2.2)).comp_tendsto
            (contDiff_fst.prodMk (CylindricalResidual.contDiff_chart.comp contDiff_snd) : ContDiff ℝ ∞ (fun w : SpaceTime => (w.1, CylindricalResidual.chart w.2))).continuous.continuousAt).trans (PhysicalCurlCovariance.cartesianPotential_forward_germ ha i
          (cylindricalPotential x l j n) hz)
      have hc := PhysicalCurlCovariance.ScaledGraph.physical_curl G (rpow_pos_of_pos (ChartScales.Q_pos n) _ : 0 < G.radialScale) hz.1 (show ∀ k, DifferentiableAt ℝ
          (fun y => nativePotential x l j n (PhysicalParticularWave.waveEquiv y) k) (G.map z) by
          intro k
          exact (contDiffAt_pi.1 (hP.comp (G.map z)
            PhysicalParticularWave.waveEquiv.contDiff.contDiffAt) k).differentiableAt (by simp))
        ((ChartScales.Q n) ^ (-ActualPrimary.h))
        ((localPotentialMode_contDiffAt_of_native x l j hf n ha i (show (z.1, CylindricalResidual.chart z.2) ∈
          ActualMeanPotentialRealization.cartesianDomain a i by
            simpa [ActualMeanPotentialRealization.cartesianDomain, PhysicalGraphBounds.radialProjection_apply,
              CylindricalResidual.chart, PolarCharts.polar] using hz.2.2) (show ContDiffAt ℝ ∞ (nativePotential x l j n)
            (PhysicalParticularWave.nativeMap ActualPrimary.h
              (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n)
              (PhysicalCurlCovariance.polarCoordinates a i (z.1, CylindricalResidual.chart z.2))) by
            rw [PhysicalCurlCovariance.polarCoordinates_forward ha i hz]
            exact hP)).differentiableAt (by simp)) hr k
      rw [(fun x l
          j n z ↦ show CurlClassBounds.cylindricalCurl PhysicalResidualBridge.ScaledGraph.radius
            (PhysicalResidualBridge.commonGraph (ChartScales.Q n) ActualPrimary.h
              (CommonWindow.index ActualPrimary.h n)).radial
            PhysicalResidualBridge.ScaledGraph.angular
            (PhysicalResidualBridge.commonGraph (ChartScales.Q n) ActualPrimary.h
              (CommonWindow.index ActualPrimary.h n)).axial
            (fun y => nativePotential x l j n (PhysicalParticularWave.waveEquiv y)) z =
          CurlClassBounds.cylindricalCurl ((copyData x l j).background.radius n)
            ((ActualParticularStageControls.directions (B := B)).radialField n)
            (fun _ => (ActualParticularStageControls.directions (B := B)).angular)
            ((ActualParticularStageControls.directions (B := B)).axialField
              (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
            (nativePotential x l j n) (PhysicalParticularWave.waveEquiv z) by
          have he := ActualParticularRealization.curl_pull PhysicalParticularWave.waveEquiv
            ((ActualParticularStageControls.assembly x l).background.radius n)
            ((ActualParticularStageControls.assembly x l).directions.radialField n)
            (fun _ => (ActualParticularStageControls.assembly x l).directions.angular)
            ((ActualParticularStageControls.assembly x l).directions.axialField
              (ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n)
            (nativePotential x l j n)
          rw [(ActualParticularCoherence.targetChart x l n).radius,
            (ActualParticularCoherence.targetChart x l n).radial,
            (ActualParticularCoherence.targetChart x l n).angular,
            (ActualParticularCoherence.targetChart x l n).axial] at he
          exact congrFun he z) x l j n] at hc
      simp [(show (ChartScales.Q n) ^ (-ActualPrimary.h) * G.radialScale =
          (ChartScales.Q n) ^ (-CoordinateAlgebra.A ActualPrimary.h) by
          change (ChartScales.Q n) ^ (-ActualPrimary.h) *
            (ChartScales.Q n) ^ (-(1/2 : ℝ)) = _
          rw [← rpow_add (ChartScales.Q_pos n)]
          congr 1
          unfold CoordinateAlgebra.A
          ring)] at hc
      exact hc) (ActualCycleParameters.particularState x) (l.2,l.1) j
    (ActualParticularDynamics.carrier_frequency (ActualParticularCycleData.preservesCarriers H) (l.2,l.1))
    n ha i hz ((native_smooth_of_invariant H hN l j hj n).1.contDiffAt
      (nativeDomain_open.mem_nhds hm)) k
  rw [nativePotential_curl_of_invariant H hN l j hj n ((fun {z : SpaceTime} (hr : 0 < z.2 0)
   (hz : PhysicalParticularWave.nativeMap ActualPrimary.h
   (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z ∈ nativeDomain) ↦ show PhysicalParticularWave.nativeMap ActualPrimary.h
   (ChartScales.Q n) (CommonWindow.index ActualPrimary.h n) z ∈
   ActualWaveRegularityData.particularPositive by
      refine ⟨hz, ?_, ?_⟩
      · change 0 < (ChartScales.Q n) ^ (-(1/2 : ℝ)) * z.2 0
        exact mul_pos (rpow_pos_of_pos (ChartScales.Q_pos n) _) hr
      · exact ActualPrimary.standardRegion.time_pos _ hz.1) hz.1 hm)] at hh
  exact hh

end NavierStokes.ActualCurrentParticularPhysical
