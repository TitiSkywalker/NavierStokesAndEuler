module

public import NavierStokes.ResidualPolarGraph
public import NavierStokes.CurrentPhysicalChartJets
public import NavierStokes.ActualCurrentParticularPhysical
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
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
public import Init.Tactics
open Real

@[expose] public section

/-!
# Normalized polar germs of the actual current particular modes

The native point below uses the actual common-cover index.  The ambient
germs retain the current solve, its chosen phase, and its Cartesian rotation.
-/

noncomputable section

namespace NavierStokes.CurrentPhysicalModeGerms

open Set Function Filter ProblemStatement
open CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff


abbrev Label (B N0 : ℕ) := ActualCurrentParticularPhysical.Label B N0

/-- The cover gap of the actual current-band graph. -/
noncomputable def commonGap (n : ℕ) : ℕ :=
  ChartScales.nativeIndex ActualPrimary.h n -
    CommonWindow.index ActualPrimary.h n

theorem liftXY_common h n d w :
    PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w) =
      PhysicalGraphBounds.scaledRadial n w :=
  PhysicalGraphBounds.liftXY_physicalLift h n w

/-- The exact common-lift chart is the same cylindrical graph as the
one used by the current physical solve. -/
theorem cylinderAt_commonLift h n d
    (hd : d ≤ ChartScales.nativeIndex h n) {a} (ha : 0 < a)
    i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n - d)).map
        (ResidualPolarGraph.cylindricalPoint a i n w) := by
  apply PhysicalResidualTZ.swapCylinder.injective
  change PhysicalResidualTZ.swapCylinder
    (ActualSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w)) =
      PhysicalResidualTZ.graphMapTZ
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
          (ChartScales.nativeIndex h n - d)) (ResidualPolarGraph.cylindricalPoint a i n w)
  rw [ResidualPolarGraph.graphMapTZ_cylindricalPoint ha h i n d hd hw]
  apply Prod.ext
  · change PhysicalResidualTZ.swapSlow
      (ActualSignedPhysicalData.cylinderAt a i (PhysicalWaveSum.commonLift h n d w)).1 =
        PhysicalMeanJetBounds.graph h n d w
    rw [ActualSignedPhysicalData.cylinderAt_fst ha i (show PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w) ∈
      PolarCharts.chartDomain a i by rwa [liftXY_common])]
    rfl
  · change (PolarCharts.chart a i
      (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w))).2 =
        (PolarCharts.chart a i (PhysicalGraphBounds.scaledRadial n w)).2
    rw [liftXY_common]

theorem radialProjection_eq_sqrt_smul n w :
    PhysicalGraphBounds.radialProjection w =
      sqrt (ChartScales.Q n) • PhysicalGraphBounds.scaledRadial n w := by
  change PhysicalGraphBounds.radialProjection w =
    sqrt (ChartScales.Q n) •
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) • PhysicalGraphBounds.radialProjection w)
  rw [smul_smul, (show sqrt (ChartScales.Q n) * ChartScales.Q n ^ (-(1 / 2 : ℝ)) = 1 by
      rw [sqrt_eq_rpow, ← rpow_add (ChartScales.Q_pos n)]
      norm_num), one_smul]

theorem physical_chart_mem n {a} i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    w ∈ ActualMeanPotentialRealization.cartesianDomain (sqrt (ChartScales.Q n) * a) i := by
  change PhysicalGraphBounds.radialProjection w ∈
    PolarCharts.chartDomain (sqrt (ChartScales.Q n) * a) i
  rw [radialProjection_eq_sqrt_smul n w]
  exact CurrentPhysicalChartJets.chartDomain_smul (sqrt_pos.2 (ChartScales.Q_pos n)) i hw

theorem physical_chart_angle n {a} (ha : 0 < a)
    i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    (PolarCharts.chart (sqrt (ChartScales.Q n) * a) i
      (PhysicalGraphBounds.radialProjection w)).2 = ResidualPolarGraph.angle a i n w := by grind [radialProjection_eq_sqrt_smul n w, ResidualPolarGraph.angle, radialProjection_eq_sqrt_smul, CurrentPhysicalChartJets.chart_smul, sqrt_pos, ChartScales.Q_pos]

/-- The physical chart uses the same angular branch as the normalized
chart, with the physical radius restored. -/
theorem physical_polarCoordinates n {a} (ha : 0 < a)
    i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    PhysicalCurlCovariance.polarCoordinates (sqrt (ChartScales.Q n) * a) i w =
      ResidualPolarGraph.cylindricalPoint a i n w := by
  simp only [PhysicalCurlCovariance.polarCoordinates, PhysicalCurlCovariance.polarInput,
    (Prod.ext (ActualSignedPhysicalData.chart_radius
        (mul_pos (sqrt_pos.2 (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw))
        (physical_chart_angle n ha i hw) : PolarCharts.chart (sqrt (ChartScales.Q n) * a) i
      (PhysicalGraphBounds.radialProjection w) =
        (PolarCharts.radius (PhysicalGraphBounds.radialProjection w), ResidualPolarGraph.angle a i n w)), ResidualPolarGraph.cylindricalPoint]

/-- The current native map uses the common index, as opposed to the
larger native index of the unmodified lift. -/
theorem nativeMap_commonChart n {a} (ha : 0 < a)
    i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    PhysicalParticularWave.nativeMap ActualPrimary.h (ChartScales.Q n)
      (CommonWindow.index ActualPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates (sqrt (ChartScales.Q n) * a) i w) =
        PhysicalParticularWave.waveEquiv
          (ActualSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) w)) := by
  rw [physical_polarCoordinates n ha i hw, PhysicalParticularWave.nativeMap,
    ← (Nat.sub_sub_self (CommonWindow.index_le_native ActualPrimary.h n) : ChartScales.nativeIndex ActualPrimary.h n - commonGap n =
   CommonWindow.index ActualPrimary.h n)]
  exact congrArg PhysicalParticularWave.waveEquiv
    (cylinderAt_commonLift ActualPrimary.h n (commonGap n) ((Nat.sub_le _ _ : commonGap n ≤ ChartScales.nativeIndex ActualPrimary.h n)) ha i hw).symm

variable {B N0 : ℕ}

/-- Pointwise equality to the literal current potential on a valid
normalized polar chart. -/
theorem localPotentialMode_eq (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier ActualPrimary.h n)
    n {a} (ha : 0 < a) i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualCurrentParticularPhysical.localPotentialMode x l j n w =
      ChartScales.Q n ^ (-ActualPrimary.h) • PhysicalCurlCovariance.realVector
        (CartesianCopySource.rotationMap
          (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) w))
          (ActualCurrentParticularPhysical.nativePotential x l j n
            (PhysicalParticularWave.waveEquiv (ActualSignedPhysicalData.cylinderAt a i
              (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) w))))) := by
  unfold ActualCurrentParticularPhysical.localPotentialMode
  rw [ActualCurrentParticularPhysical.periodic_cylinderPoint_eq_chart
    (ActualCurrentParticularPhysical.cylindricalPotential_periodic x l j hf n)
    (mul_pos (sqrt_pos.2 (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw)]
  unfold ActualCurrentParticularPhysical.cylindricalPotential
  rw [nativeMap_commonChart n ha i hw, (fun h d ↦ show CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w) =
   CartesianCopySource.rotationMap
   (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift h n d w)) by
      rw [liftXY_common]
      exact (CurrentPhysicalChartJets.rotationMap_smul
        (rpow_pos_of_pos (ChartScales.Q_pos n) (-(1 / 2 : ℝ)))
        (PhysicalGraphBounds.radialProjection w)).symm) ActualPrimary.h (commonGap n),
    map_smul, (fun c v ↦ show PhysicalCurlCovariance.realVector (c • v) =
        c • PhysicalCurlCovariance.realVector v by
        ext i
        fin_cases i <;> simp [Complex.real_smul])]

theorem localPressureMode_eq (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier ActualPrimary.h n)
    n {a} (ha : 0 < a) i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualCurrentParticularPhysical.localPressureMode x l j n w =
      ChartScales.Q n ^ (-2 * CoordinateAlgebra.A ActualPrimary.h) *
        (ActualCurrentParticularPhysical.nativePressure x l j n
          (PhysicalParticularWave.waveEquiv (ActualSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) w)))).re := by
  rw [ActualCurrentParticularPhysical.localPressureMode_eq_chart x l j hf n
    (mul_pos (sqrt_pos.2 (ChartScales.Q_pos n)) ha) i (physical_chart_mem n i hw)]
  unfold ActualCurrentParticularPhysical.cylindricalPressure
  rw [nativeMap_commonChart n ha i hw]

/-- Ambient germ equality, suitable for ordinary Cartesian derivatives
of every order, with the actual common-cover lift. -/
theorem localPotentialMode_germ (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier ActualPrimary.h n)
    n {a} (ha : 0 < a) i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualCurrentParticularPhysical.localPotentialMode x l j n =ᶠ[𝓝 w] fun y =>
      ChartScales.Q n ^ (-ActualPrimary.h) • PhysicalCurlCovariance.realVector
        (CartesianCopySource.rotationMap
          (PhysicalGraphBounds.liftXY (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) y))
          (ActualCurrentParticularPhysical.nativePotential x l j n
            (PhysicalParticularWave.waveEquiv (ActualSignedPhysicalData.cylinderAt a i
              (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) y))))) := by
  filter_upwards [ResidualPolarGraph.eventually_chartDomain i n hw] with y hy
  exact localPotentialMode_eq x l j hf n ha i hy

theorem localPressureMode_germ (x : CycleState (Label B N0)) l
    j (hf : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier ActualPrimary.h n)
    n {a} (ha : 0 < a) i {w}
    (hw : PhysicalGraphBounds.scaledRadial n w ∈ PolarCharts.chartDomain a i) :
    ActualCurrentParticularPhysical.localPressureMode x l j n =ᶠ[𝓝 w] fun y =>
      ChartScales.Q n ^ (-2 * CoordinateAlgebra.A ActualPrimary.h) *
        (ActualCurrentParticularPhysical.nativePressure x l j n
          (PhysicalParticularWave.waveEquiv (ActualSignedPhysicalData.cylinderAt a i
            (PhysicalWaveSum.commonLift ActualPrimary.h n (commonGap n) y)))).re := by
  filter_upwards [ResidualPolarGraph.eventually_chartDomain i n hw] with y hy
  exact localPressureMode_eq x l j hf n ha i hy

end NavierStokes.CurrentPhysicalModeGerms
