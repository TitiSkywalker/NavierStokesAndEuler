module

public import NavierStokes.CycleStateCoherence
public import NavierStokes.ActualMeanPotentialRealization
public import NavierStokes.LocalMeanPhysicalBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.ActualInitialCoherence
public import NavierStokes.ActualInitialMean
public import NavierStokes.PhysicalStageBounds
open Real

@[expose] public section

/-!
# Physical mean fields glued from their actual valid bands

Only overlapping valid slow strips are compared. The physical field is
defined by a valid-band choice, and its value is proved independent of that
choice. Native moving mean classes supply the physical derivative estimates.
-/

noncomputable section

namespace NavierStokes.ActualMeanPhysicalData

open Set Function Filter ProblemStatement
open PhysicalResidualNaturality GaugeStateCoherence
open scoped Topology ContDiff BigOperators

abbrev Plane := PressureStream.Plane
abbrev Point := PressureStream.Lift Plane
abbrev Scalar := ℕ → Point → ℝ

/-- One common index and one band floor for every field in the construction. -/
structure Atlas (h : ℝ) (N Δ : ℕ) where
  index : ℕ → ℕ
  index_le : ∀ n ≥ N, index n ≤ ChartScales.nativeIndex h n
  gap_le : ∀ n ≥ N, ChartScales.nativeIndex h n - index n ≤ Δ

noncomputable def Atlas.gap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ) (n : ℕ) : ℕ :=
  ChartScales.nativeIndex h n - A.index n

theorem Atlas.index_eq {h} {N Δ} (A : Atlas h N Δ) {n} (hn : N ≤ n) :
    ChartScales.nativeIndex h n - A.gap n = A.index n :=
  Nat.sub_sub_self (A.index_le n hn)

noncomputable def commonAtlas (h : ℝ) (hh : 0 ≤ h) (N : ℕ) :
    Atlas h N (CorrectionInitialization.CommonWindow.gap h) where
  index := CorrectionInitialization.CommonWindow.index h
  index_le n _ := CorrectionInitialization.CommonWindow.index_le_native h n
  gap_le n _ := CorrectionInitialization.CommonWindow.gap_le h hh n

noncomputable def Atlas.chart {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ) (n : ℕ) : Point →L[ℝ] Point :=
  VariableGaugeMean.physicalToChartTZ h n (A.index n)

noncomputable def overlap (h : ℝ) (U : Set Plane) (n m : ℕ) : Set Plane :=
  U ∩ (bandSlowEquiv h n m) ⁻¹' U

theorem overlap_open h {U} (hU : IsOpen U) n m :
    IsOpen (overlap h U n m) :=
  hU.inter (hU.preimage (bandSlowEquiv h n m).continuous)

theorem power_scale_cancel (hdegree : ℝ) n m :
    ChartScales.Q n ^ (-hdegree) * (ChartScales.Q n / ChartScales.Q m) ^ hdegree =
      ChartScales.Q m ^ (-hdegree) := by
  rw [div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le,
    ← mul_div_assoc, ← rpow_add (ChartScales.Q_pos n), neg_add_cancel,
    rpow_zero, one_div, rpow_neg (ChartScales.Q_pos m).le]

/-- This law is required only where both original band formulas are valid. -/
def Atlas.OverlapLaw {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (degree : ℝ) (f : Scalar) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    ∀ x, x.2.1 ∈ overlap h U n m →
      f n x = (ChartScales.Q n / ChartScales.Q m) ^ degree * f m (bandChartEquiv h n m k x)

def Atlas.Valid {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (z : Point) (n : ℕ) : Prop :=
  N ≤ n ∧ 0 < z.2.1.1 ∧ (A.chart n z).2.1 ∈ U

theorem Atlas.values_eq_ordered {h degree} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U degree f)
    {z} {n m} (hn : A.Valid U z n) (hm : A.Valid U z m)
    (hi : A.index n ≤ A.index m) :
    ChartScales.Q n ^ (-degree) * f n (A.chart n z) =
      ChartScales.Q m ^ (-degree) * f m (A.chart m z) := by
  let k := A.index m - A.index n
  have hk : A.index n + k = A.index m := Nat.add_sub_of_le hi
  have hc := (fun {h : ℝ} {N Δ : ℕ} A
      (n m k : ℕ) (hi : A.index n + k = A.index m) z ↦ show bandChartEquiv h n m k (A.chart n z) = A.chart m z by
      simp only [chart, bandChartEquiv_apply, PhysicalMeanJetBounds.physicalToChartTZ_apply,
        bandSlowEquiv_apply, (fun (i k : ℕ) Y ↦ show TemporalMeanUpdate.coverMap k (TemporalMeanUpdate.coverMap i Y) =
            TemporalMeanUpdate.coverMap (i + k) Y by
            simp only [MeanChartCompatibility.coverMap_eq_coverPower, CommonCoverSolve.coverPower_apply]
            rw [add_comm i k, pow_add, _root_.mul_apply_eq_comp]), hi]
      apply Prod.ext
      · change (ChartScales.Q n / ChartScales.Q m) ^ (1 / 2 : ℝ) *
          (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.1) = _
        rw [mul_left_comm, ← mul_assoc, power_scale_cancel]
        rfl
      · apply Prod.ext
        · grind [rpow_neg_one, (ChartScales.Q_pos n).ne', (ChartScales.Q_pos m).ne', mul_left_comm, ← mul_assoc, power_scale_cancel, ChartScales.Q_pos]
        · rfl) A n m k hk z
  rw [H n hn.1 m hm.1 k hk _ (show (A.chart n z).2.1 ∈ overlap h U n m by
      refine ⟨hn.2.2, ?_⟩
      change (bandChartEquiv h n m k (A.chart n z)).2.1 ∈ U
      rw [hc]
      exact hm.2.2), hc, ← mul_assoc, power_scale_cancel]

theorem Atlas.values_eq {h degree} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U degree f)
    {z} {n m} (hn : A.Valid U z n) (hm : A.Valid U z m) :
    ChartScales.Q n ^ (-degree) * f n (A.chart n z) =
      ChartScales.Q m ^ (-degree) * f m (A.chart m z) := by
  rcases le_total (A.index n) (A.index m) with hi | hi
  · exact A.values_eq_ordered H hn hm hi
  · exact (A.values_eq_ordered H hm hn hi).symm

noncomputable def Atlas.physical {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (degree : ℝ) (f : Scalar) (z : Point) : ℝ := by
  classical
  exact if hz : ∃ n, A.Valid U z n then
    ChartScales.Q (Classical.choose hz) ^ (-degree) *
      f (Classical.choose hz) (A.chart (Classical.choose hz) z)
  else 0

theorem Atlas.physical_eq {h degree} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U degree f)
    {z} {n} (hn : A.Valid U z n) :
    A.physical U degree f z = ChartScales.Q n ^ (-degree) * f n (A.chart n z) := by
  have hz : ∃ n, A.Valid U z n := ⟨n, hn⟩
  rw [physical, dite_eq_left hz]
  exact A.values_eq H (Classical.choose_spec hz) hn

/-- The physical field is constructed from overlapping valid bands. No
reference band is evaluated outside its original slow strip. -/
noncomputable def Atlas.family {h degree : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {f : Scalar} (H : A.OverlapLaw U degree f) :
    PhysicalMeanJetBounds.CoherentFamily h degree N Δ U ℝ where
  native := f
  physical := A.physical U degree f
  gap := A.gap
  gap_le := A.gap_le
  gap_native n _ := Nat.sub_le _ _
  coherent := by
    intro n hn z ht hu
    rw [A.index_eq hn] at hu ⊢
    exact A.physical_eq H ⟨hn, ht, hu⟩

/-! ## Extracting scalar families from actual state overlap -/

def Atlas.StateOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (u : CorrectionState.State Point) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    StateOn (PhysicalMeanDomain.slowDomain (overlap h U n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m

theorem Atlas.StateOverlap.angular {h} {N Δ} {A : Atlas h N Δ}
    {U} {u} (H : A.StateOverlap U u) :
    A.OverlapLaw U (CoordinateAlgebra.A h) u.mean.angular := by
  intro n hn m hm k hk x hx
  exact (H n hn m hm k hk).mean.angular x hx

theorem Atlas.StateOverlap.pressure {h} {N Δ} {A : Atlas h N Δ}
    {U} {u} (H : A.StateOverlap U u) :
    A.OverlapLaw U (2 * CoordinateAlgebra.A h) u.pressure := by
  intro n hn m hm k hk x hx
  simpa [(fun h (n m : ℕ) ↦ show bandVelocityScale h n m * bandVelocityScale h n m =
        (ChartScales.Q n / ChartScales.Q m) ^ (2 * CoordinateAlgebra.A h) by
      unfold bandVelocityScale
      rw [← rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)), two_mul])] using (H n hn m hm k hk).pressure x hx

noncomputable def Atlas.angularFamily {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) := A.family H.angular

noncomputable def Atlas.pressureFamily {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    {U : Set Plane} {u : CorrectionState.State Point} (H : A.StateOverlap U u) := A.family H.pressure

/-! ## The literal initialized mean and pressure -/

open CorrectionInitialization.ActualPrimary

noncomputable def initialAtlas (N : ℕ) := commonAtlas h outgoing.data.h_pos.le N

theorem initialized_overlap B N0 N :
    (initialAtlas N).StateOverlap standardRegion.carrier (ActualInitialCoherence.initialized B N0) := by
  intro n hn m hm k hk
  exact ActualInitialCoherence.initialized_on_overlap B N0 n m k hk

noncomputable def initialAngularFamily (B N0 N : ℕ) :=
  (initialAtlas N).angularFamily (initialized_overlap B N0 N)

noncomputable def initialPressureFamily (B N0 N : ℕ) :=
  (initialAtlas N).pressureFamily (initialized_overlap B N0 N)

theorem initial_mean_moving B N0 :
    MeanStateRegularity.MovingTriple standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (ActualInitialCoherence.initialized B N0).mean :=
  (ActualInitialCoherence.initialized_primitive B N0).mean

theorem initial_pressure_moving B N0 :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (ActualInitialCoherence.initialized B N0).pressure :=
  (ActualInitialCoherence.initialized_primitive B N0).pressure
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length
    (congrArg (fun s => s.pressure)
      (ActualInitialCoherence.initialized_reconstructed B N0))

/-! ## Native classes supply the jets; no physical estimate is an input -/

theorem initial_nativeJets_of_class {α} {f : Scalar}
    (H : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer f)
    (hc : WeightedClasses.MeanClass ActualInitialMean.strip α f)
    N (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α) f := by
  apply PhysicalMeanJetBounds.NativeJets.of_movingMeanClass standardRegion
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (div_pos (FinalSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
    (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
    H.smooth H.supported hc N (fun _ _ => rfl) (C := 1) (p := 1) le_rfl
  intro n hn
  simpa [one_mul, pow_one] using (fun {n : ℕ} hn ↦ show BaseContextAssembly.slowScale n ≤ ChartScales.S n by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      unfold BaseContextAssembly.slowScale
      apply max_le
      · dsimp [ChartScales.S]
        nlinarith only [hn, hn']
      · exact le_rfl) (hN.trans hn)

theorem initialAngular_nativeJets B N0 N (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (9 / 10))
      (initialAngularFamily B N0 N).native :=
  initial_nativeJets_of_class (initial_mean_moving B N0).angular
    (ActualInitialMean.initial_cumulative_bounds B N0).velocity.angular N hN

theorem initialPressure_nativeJets B N0 N (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (9 / 10))
      (initialPressureFamily B N0 N).native :=
  initial_nativeJets_of_class (initial_pressure_moving B N0)
    (ActualInitialMean.initial_cumulative_bounds B N0).pressure N hN

/-! ## Scalar stream overlap from the actual primitive operators -/

def Atlas.ContextOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (c : CorrectionState.Context Point) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    ContextOn (PhysicalMeanDomain.slowDomain (overlap h U n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) c c n m

def Atlas.GaugeOverlap {h : ℝ} {N Δ : ℕ} (A : Atlas h N Δ)
    (U : Set Plane) (g : VariableGaugeMean.GaugeData Plane) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, ∀ k, A.index n + k = A.index m →
    GaugeOn (overlap h U n m) (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k g g n m

theorem temporalPotential_moving {coord} (U : LocalSignedRequest.SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    h index :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.temporalPotential g h index c u) := by
  convert! MeanStageRegularity.MovingField.streamPotential (MeanStageRegularity.MovingField.temporalAtIndex
      (HP.axial_reconstructed ha hd hell hfixed) h index) ha g.radial.inner_lt_outer
    hd g.radial.frequency g.radial.radialDirection using 1
  funext n x
  simp [VariableGaugeMean.temporalPotential, hell]

theorem Atlas.temporal_overlap {h} {N Δ} (A : Atlas h N Δ)
    (U : LocalSignedRequest.SlowRegion (2 * h))
    g c
    u
    (HC : A.ContextOverlap U.carrier c) (HS : A.StateOverlap U.carrier u)
    (HG : A.GaugeOverlap U.carrier g)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength (2 * h))
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure) :
    A.OverlapLaw U.carrier (CoordinateAlgebra.A h - 1 / 2)
      (VariableGaugeMean.temporalPotential g h A.index c u) := by
  intro n hn m hm k hk x hx
  have Hz := HP.axial_reconstructed ha hd hell hfixed
  have he := (TemporalStateCoherence.temporalPotential_on (bandScale_pos n m) (bandSlowEquiv h n m) k
      (overlap_open h U.isOpen n m) U.isOpen (fun _ hx => hx.2) g g c c u u h A.index A.index
      n m ha hd (HG n hn m hm k hk) (HS n hn m hm k hk) (HC n hn m hm k hk)
      (TemporalStateCoherence.clock_band_transport h n m _ _ k hk)
      (Hz.smooth m) (Hz.periodic m) (show VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (g.length m)
      U.carrier (u.axialResidual c m) by
          rw [hell]
          exact Hz.supported m)) x hx
  simp [(fun h (n m : ℕ) ↦ show bandVelocityScale h n m / bandScale n m =
        (ChartScales.Q n / ChartScales.Q m) ^ (CoordinateAlgebra.A h - 1 / 2) by
      rw [rpow_sub (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))]
      rfl)] at he ⊢
  exact he

theorem rankPotential_moving {coord} (U : LocalSignedRequest.SlowRegion coord)
    g (r : CorrectionState.RankData Plane)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (HG : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.rankPotential g r c u) := by
  convert! MeanStageRegularity.MovingField.streamPotential (MeanStageRegularity.rankDesired_moving HG hell) HG.primitive_inner_pos
    g.radial.inner_lt_outer HG.exponent_pos g.radial.frequency g.radial.radialDirection using 1
  funext n x
  simp [VariableGaugeMean.rankPotential, hell]

def Atlas.RankOverlap {h : ℝ} {N Δ : ℕ} (_A : Atlas h N Δ)
    (U : Set Plane) (r : CorrectionState.RankData Plane) : Prop :=
  ∀ n ≥ N, ∀ m ≥ N, RankStateCoherence.RankOn (overlap h U n m) (bandSlowEquiv h n m)
    (bandScale n m) (bandVelocityScale h n m) r r n m

theorem Atlas.rank_overlap {h} {N Δ} (A : Atlas h N Δ)
    (U : LocalSignedRequest.SlowRegion (2 * h))
    g r
    c u
    (HC : A.ContextOverlap U.carrier c) (HS : A.StateOverlap U.carrier u)
    (HG : A.GaugeOverlap U.carrier g) (HR : A.RankOverlap U.carrier r)
    (HP : MeanStateRegularity.PrimitiveData U g.radial.inner g.radial.outer c u)
    (HF : LocalRankDefect.RankGeometry g r U.carrier c u) :
    A.OverlapLaw U.carrier (CoordinateAlgebra.A h - 1 / 2)
      (VariableGaugeMean.rankPotential g r c u) := by
  intro n hn m hm k hk x hx
  have he := (RankStateCoherence.rankPotential_on (bandScale_pos n m)
      (rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne'
      (bandSlowEquiv h n m) k (overlap_open h U.isOpen n m) U.isOpen (fun _ hx => hx.2)
      (HS n hn m hm k hk) (HC n hn m hm k hk) (CycleStateCoherence.debtRegular_of_primitive HP HF.primitive_inner_pos g.radial.inner_lt_outer m) (HR n hn m hm) (HG n hn m hm k hk) HF) x hx
  simp [ bandScale,
    ← rpow_sub (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))] at he ⊢
  exact he

/-! ## The actual initial temporal and rank streams -/

theorem initial_context_overlap B N :
    (initialAtlas N).ContextOverlap standardRegion.carrier (commonContext B) := by
  intro n hn m hm k hk
  exact ActualInitialCoherence.context_band B
    (fun s hs => standardRegion.time_pos s hs.1) n m k hk

theorem initial_gauge_overlap N :
    (initialAtlas N).GaugeOverlap standardRegion.carrier commonGauge := by
  intro n hn m hm k hk
  exact ActualInitialCoherence.commonGauge_on
    (fun s hs => standardRegion.time_pos s hs.1) n m k hk

noncomputable def initialTemporalScalar (B N0 : ℕ) : Scalar :=
  VariableGaugeMean.temporalPotential commonGauge h (CorrectionInitialization.CommonWindow.index h)
    (commonContext B) (ActualInitialCoherence.primary B N0)

noncomputable def initialRankScalar (B N0 : ℕ) : Scalar :=
  VariableGaugeMean.rankPotential commonGauge rankData (commonContext B) (ActualInitialCoherence.temporal B N0)

theorem initialTemporal_overlap B N0 N :
    (initialAtlas N).OverlapLaw standardRegion.carrier (CoordinateAlgebra.A h - 1 / 2)
      (initialTemporalScalar B N0) := (initialAtlas N).temporal_overlap standardRegion commonGauge (commonContext B)
    (ActualInitialCoherence.primary B N0) (initial_context_overlap B N) ((show (initialAtlas N).StateOverlap standardRegion.carrier (ActualInitialCoherence.primary B N0) by
        intro n hn m hm k hk
        exact ActualInitialCoherence.primary_band_of_seed B N0 n m k hk
          (overlap_open h standardRegion.isOpen n m) inter_subset_left (fun _ hx => hx.2)
          (ActualInitialCoherence.seed_primitive B N0)
          (ActualInitialCoherence.seed_band B N0 n m k hk inter_subset_left (fun _ hx => hx.2))))
    (initial_gauge_overlap N) (ActualInitialCoherence.primary_primitive B N0)
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl

theorem initialRank_overlap B N0 N :
    (initialAtlas N).OverlapLaw standardRegion.carrier (CoordinateAlgebra.A h - 1 / 2)
      (initialRankScalar B N0) := (initialAtlas N).rank_overlap standardRegion commonGauge rankData (commonContext B)
    (ActualInitialCoherence.temporal B N0) (initial_context_overlap B N) ((show (initialAtlas N).StateOverlap standardRegion.carrier (ActualInitialCoherence.temporal B N0) by
        intro n hn m hm k hk
        exact ActualInitialCoherence.temporal_band_of_seed B N0 n m k hk
          (overlap_open h standardRegion.isOpen n m) inter_subset_left (fun _ hx => hx.2)
          (ActualInitialCoherence.seed_primitive B N0)
          (ActualInitialCoherence.seed_band B N0 n m k hk inter_subset_left (fun _ hx => hx.2))))
    (initial_gauge_overlap N) ((show (initialAtlas N).RankOverlap standardRegion.carrier rankData by
        intro n hn m hm
        exact RankStateCoherence.normalized_rank_on outgoing.data.h_pos outgoing.data.h_lt_half
          rankAmplitude outgoing.data.core.lam rankInner rankOuter n m
          (fun s hs => standardRegion.time_pos s hs.1))) (ActualInitialCoherence.temporal_primitive B N0)
    (ActualInitialCoherence.rank_geometry_of_primitive B _ (ActualInitialCoherence.temporal_primitive B N0))

noncomputable def initialTemporalFamily (B N0 N : ℕ) :=
  (initialAtlas N).family (initialTemporal_overlap B N0 N)

noncomputable def initialRankFamily (B N0 N : ℕ) :=
  (initialAtlas N).family (initialRank_overlap B N0 N)

theorem initialTemporal_moving B N0 :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialTemporalScalar B N0) :=
  temporalPotential_moving standardRegion commonGauge (commonContext B) (ActualInitialCoherence.primary B N0)
    (ActualInitialCoherence.primary_primitive B N0) (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl h
    (CorrectionInitialization.CommonWindow.index h)

theorem initialRank_moving B N0 :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialRankScalar B N0) :=
  rankPotential_moving standardRegion commonGauge rankData (commonContext B) (ActualInitialCoherence.temporal B N0)
    (ActualInitialCoherence.rank_geometry_of_primitive B _ (ActualInitialCoherence.temporal_primitive B N0))
    commonGauge_length

/-! ## Stream classes derived from the actual sources -/

theorem rankPotential_class {coord A0 B0 α cL cR}
    (U : LocalSignedRequest.SlowRegion coord)
    g (r : CorrectionState.RankData Plane)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    ha hcL hcR
    ε L hε hεone hL
    (HG : LocalRankDefect.RankGeometry g r U.carrier c u)
    (HP : RankStateBounds.NormalizedParameters coord A0 B0 r U.carrier) (hB : B0 ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer)
    (HD : WeightedClasses.UnweightedClass
      (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL)
      α (CorrectionState.debt c u)) :
    WeightedClasses.MeanClass
      (LocalSignedRequest.movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (VariableGaugeMean.rankPotential g r c u) := by
  obtain ⟨lo, hi, hlo, hA, hF, hE, hG, hH⟩ :=
    RankStateBounds.containingShell U HG.inner_pos HG.inner_lt_outer
  have hC (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : lo ≤ r.length n x * r.inner := by
    rw [HP.length n x hx]
    exact hG x hx
  have hD (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ hi := by
    rw [HP.length n x hx]
    exact hH x hx
  exact RankStateBounds.fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL
    hleft hright (HG.potential_localShell hlo hA U.isOpen hC hD) (fun n ↦ show VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier (VariableGaugeMean.rankPotential g r c u n) by
        intro z hz hne
        simpa [HP.length n _ hz] using (HG.potential_supportedGauge n z hz hne)) (LocalRankDefect.RankGeometry.potential_class hlo hA hcL hcR
        ε L hε hεone hL U.carrier U.isOpen HG hC hD ((RankStateBounds.rankSources_fixedClass U HG HP hB hlo hcL hcR
            hF hE ε L hε hεone hL HD).2))

theorem initialTemporal_nativeJets B N0 N (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (1 - ChartScales.kappa))
      (initialTemporalFamily B N0 N).native := initial_nativeJets_of_class (initialTemporal_moving B N0) ((show WeightedClasses.MeanClass ActualInitialMean.strip (1 - ChartScales.kappa) (initialTemporalScalar B N0) by
      have Hz := (ActualInitialCoherence.primary_primitive B N0).axial_reconstructed
        (PrimaryTargetBounds.leftRadius_pos nominal)
        (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl
      convert! (VariableGaugeMean.meanClass_temporalStreamPotential standardRegion
          (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
          (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
          (div_pos (FinalSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
          (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
          (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
          outgoing.data.h_pos.le (fun n => le_max_right 1 (ChartScales.S n))
          (CorrectionInitialization.CommonWindow.index h) (CorrectionInitialization.CommonWindow.gap h)
          (CorrectionInitialization.CommonWindow.native_le_index_add h outgoing.data.h_pos.le)
          Hz.smooth Hz.periodic Hz.supported ((ActualInitialMean.primary_bounds B N0).2.2.2.1) commonGauge.radial.frequency
          (fun _ => commonGauge.radial.radialDirection)) using 1)) N hN

theorem initialRank_nativeJets B N0 N (hN : 1 ≤ N) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * (1 - ChartScales.kappa))
      (initialRankFamily B N0 N).native := initial_nativeJets_of_class (initialRank_moving B N0) ((show WeightedClasses.MeanClass ActualInitialMean.strip (1 - ChartScales.kappa) (initialRankScalar B N0) by
      exact rankPotential_class standardRegion commonGauge rankData (commonContext B)
        (ActualInitialCoherence.temporal B N0) (PrimaryTargetBounds.leftRadius_pos nominal)
        (div_pos (FinalSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
        (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
        (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
        (ActualInitialCoherence.rank_geometry_of_primitive B _ (ActualInitialCoherence.temporal_primitive B N0))
        (rankData_parameters standardRegion.carrier) rankAmplitude_pos.ne'
        active_left_before_rank rank_before_active_right ((ActualInitialMean.primary_mean_data B N0).temporal_debt_bounds
            (ActualInitialMean.temporal_bounds B N0)))) N hN

/-! ## One atlas for the literal correction recurrence -/

open CorrectionStep CorrectionState

/-- The inputs are the seed and the two actual wave insertions per cycle.
Mean and pressure overlap at later states is proved from these data. -/
structure CycleData {ι : Type} (G : CycleStateCoherence.Geometry) (N Δ : ℕ)
    (p : ℕ → CycleParameters ι) (c : Context Point) (seed : CycleState ι)
    (U : LocalSignedRequest.SlowRegion (2 * G.h)) where
  atlas : Atlas G.h N Δ
  index_eq : atlas.index = G.index
  realizes : ∀ j, CycleStateCoherence.Realizes G (p j) c
  context : atlas.ContextOverlap U.carrier c
  seed_state : atlas.StateOverlap U.carrier seed.state
  seed_axis : ∀ n ≥ N, ∀ m ≥ N, ∀ k, atlas.index n + k = atlas.index m →
    CycleStateCoherence.AxisBand G (overlap G.h U.carrier n m) n m k seed.axisymmetricAlias
  primitive : MeanStateRegularity.PrimitiveData U G.inner G.outer c seed.state
  rank : LocalRankDefect.RankGeometry G.gauge G.rank U.carrier c seed.state
  covariance_particular : ∀ j, let x := CycleState.iterate p c seed j
    ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
      (SignedMeanGain.covarianceIncrement x.state.oscillation
        ((p j).particularVelocity x.coefficients c x.state) i l)
  covariance_signed : ∀ j, let x := CycleState.iterate p c seed j
    ∀ i l, GaugeMomentBalances.MovingField U G.inner G.outer
      (SignedMeanGain.covarianceIncrement ((p j).afterParticular x.coefficients c x.state).oscillation
        ((p j).signedVelocity x.coefficients c x.state) i l)
  waves : ∀ n ≥ N, ∀ m ≥ N, ∀ k, atlas.index n + k = atlas.index m →
    ∀ j, let x := CycleState.iterate p c seed j
      CycleStateCoherence.CycleWavesOn G (p j) x.coefficients c x.state
        (overlap G.h U.carrier n m) n m k

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

include D

theorem at_pair n (hn : N ≤ n) m (hm : N ≤ m) k
    (hk : D.atlas.index n + k = D.atlas.index m) j :
    CycleStateCoherence.StateBand G (overlap G.h U.carrier n m) n m k (CycleState.iterate p c seed j).state ∧
    CycleStateCoherence.AxisBand G (overlap G.h U.carrier n m) n m k (CycleState.iterate p c seed j).axisymmetricAlias ∧
    MeanStateRegularity.PrimitiveData U G.inner G.outer c (CycleState.iterate p c seed j).state :=
  CycleStateCoherence.iterate_state_axis G p c seed D.realizes
    (overlap_open G.h U.isOpen n m) inter_subset_left n m k
    (by simpa [D.index_eq] using hk) (fun _ hx => hx.2)
    (D.context n hn m hm k hk) (D.seed_state n hn m hm k hk) (D.seed_axis n hn m hm k hk)
    D.primitive D.rank D.covariance_particular D.covariance_signed (D.waves n hn m hm k hk) j

theorem state_overlap j :
    D.atlas.StateOverlap U.carrier (CycleState.iterate p c seed j).state :=
  fun n hn m hm k hk => (D.at_pair n hn m hm k hk j).1

theorem primitives j :
    MeanStateRegularity.PrimitiveData U G.inner G.outer c (CycleState.iterate p c seed j).state :=
  (D.at_pair N le_rfl N le_rfl 0 (by simp) j).2.2

theorem inner_eq j : (p j).gauge.radial.inner = G.inner := by
  rw [(D.realizes j).gauge]
  rfl

theorem outer_eq j : (p j).gauge.radial.outer = G.outer := by
  rw [(D.realizes j).gauge]
  rfl

theorem rank_geometry j :
    LocalRankDefect.RankGeometry (p j).gauge (p j).rank U.carrier c (CycleState.iterate p c seed j).state := by
  rw [(D.realizes j).gauge, (D.realizes j).rank]
  exact MeanStageRegularity.rankGeometry_for_state (D.primitives j) G.inner_pos G.inner_lt_outer D.rank

theorem stage_primitives j :
    CycleStateCoherence.StagePrimitives G (p j) (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state U := by
  apply CycleStateCoherence.stage_primitives (D.realizes j)
  · simpa [D.inner_eq, D.outer_eq] using D.primitives j
  · simp [D.inner_eq, D.outer_eq, D.covariance_particular]
  · simpa [D.inner_eq, D.outer_eq] using D.covariance_signed j
  · exact D.rank_geometry j

theorem stage_transport j n (hn : N ≤ n) m (hm : N ≤ m) k
    (hk : D.atlas.index n + k = D.atlas.index m) :
    CycleStateCoherence.CycleTransport G (p j) (CycleState.iterate p c seed j).coefficients c
      (CycleState.iterate p c seed j).state (overlap G.h U.carrier n m) n m k := by
  apply CycleStateCoherence.cycle_transport (D.realizes j) (overlap_open G.h U.isOpen n m)
    inter_subset_left n m k (by simpa [D.index_eq] using hk) (fun _ hx => hx.2)
    (D.context n hn m hm k hk) (D.state_overlap j n hn m hm k hk)
  · simpa [D.inner_eq, D.outer_eq] using D.primitives j
  · simp [D.inner_eq, D.outer_eq, D.covariance_particular]
  · simpa [D.inner_eq, D.outer_eq] using D.covariance_signed j
  · exact D.rank_geometry j
  · exact D.waves n hn m hm k hk j

noncomputable def temporalScalar (_D : CycleData G N Δ p c seed U) (j : ℕ) : Scalar :=
  VariableGaugeMean.temporalPotential (p j).gauge (p j).timeExponent (p j).commonIndex c
    ((p j).afterSigned (CycleState.iterate p c seed j).coefficients c (CycleState.iterate p c seed j).state)

noncomputable def rankScalar (_D : CycleData G N Δ p c seed U) (j : ℕ) : Scalar :=
  VariableGaugeMean.rankPotential (p j).gauge (p j).rank c
    ((p j).afterTemporal (CycleState.iterate p c seed j).coefficients c (CycleState.iterate p c seed j).state)

theorem gauge_overlap j : D.atlas.GaugeOverlap U.carrier (p j).gauge := by
  intro n hn m hm k hk
  exact (D.realizes j).gauge_on n m k (by simpa [D.index_eq] using hk)
    (fun s hs => U.time_pos s hs.1)

theorem rank_overlap_data j : D.atlas.RankOverlap U.carrier (p j).rank :=
  fun n _ m _ => (D.realizes j).rank_on n m (fun s hs => U.time_pos s hs.1)

theorem signed_overlap j : D.atlas.StateOverlap U.carrier
    ((p j).afterSigned (CycleState.iterate p c seed j).coefficients c (CycleState.iterate p c seed j).state) :=
  fun n hn m hm k hk => (D.stage_transport j n hn m hm k hk).signed

theorem temporalState_overlap j : D.atlas.StateOverlap U.carrier
    ((p j).afterTemporal (CycleState.iterate p c seed j).coefficients c (CycleState.iterate p c seed j).state) :=
  fun n hn m hm k hk => (D.stage_transport j n hn m hm k hk).temporal

theorem temporalScalar_overlap j :
    D.atlas.OverlapLaw U.carrier (CoordinateAlgebra.A G.h - 1 / 2) (D.temporalScalar j) := by
  simpa [temporalScalar, (D.realizes j).timeExponent, (D.realizes j).index, D.index_eq] using (D.atlas.temporal_overlap U (p j).gauge c _ D.context (D.signed_overlap j)
      (D.gauge_overlap j) (D.stage_primitives j).signed (D.realizes j).inner_pos
      (D.realizes j).exponent_pos (D.realizes j).length rfl)

theorem rankScalar_overlap j :
    D.atlas.OverlapLaw U.carrier (CoordinateAlgebra.A G.h - 1 / 2) (D.rankScalar j) :=
  D.atlas.rank_overlap U (p j).gauge (p j).rank c _ D.context (D.temporalState_overlap j)
    (D.gauge_overlap j) (D.rank_overlap_data j) (D.stage_primitives j).temporal
    (D.stage_primitives j).rankGeometry

noncomputable def temporalFamily (j : ℕ) := D.atlas.family (D.temporalScalar_overlap j)
noncomputable def rankFamily (j : ℕ) := D.atlas.family (D.rankScalar_overlap j)

theorem temporal_moving j :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.temporalScalar j) := by
  have H := temporalPotential_moving U (p j).gauge c _ (D.stage_primitives j).signed
    (D.realizes j).inner_pos (D.realizes j).exponent_pos (D.realizes j).length rfl
    (p j).timeExponent (p j).commonIndex
  simp [D.inner_eq, D.outer_eq] at H
  exact H

theorem rank_moving j :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.rankScalar j) := by
  have H := rankPotential_moving U (p j).gauge (p j).rank c _ (D.stage_primitives j).rankGeometry
    (D.realizes j).length
  simp [D.inner_eq, D.outer_eq] at H
  exact H

theorem reconstructed
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure = seed.state.pressure)
    j :
    (VariableGaugeMean.reconstructState G.gauge c (CycleState.iterate p c seed j).state).pressure =
      (CycleState.iterate p c seed j).state.pressure := by
  cases j with
  | zero => exact hseed
  | succ j =>
      have H := (p j).next_reconstructed (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state
      simp [(D.realizes j).gauge] at H
      exact H

theorem pressure_moving
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure = seed.state.pressure)
    j :
    GaugeMomentBalances.MovingField U G.inner G.outer (CycleState.iterate p c seed j).state.pressure :=
  (D.primitives j).pressure G.inner_pos (ChartScales.radialExponent_pos G.h G.h_pos.le)
    (fun _ => rfl) (D.reconstructed hseed j)

end CycleData

/-! ## Concrete initialization of the overlap-preserving recurrence -/

noncomputable def initialGeometry : CycleStateCoherence.Geometry where
  h := h
  inner := PrimaryTargetBounds.leftRadius nominal
  outer := PrimaryTargetBounds.rightRadius nominal
  frequency := 1
  rankAmplitude := rankAmplitude
  rankShape := outgoing.data.core.lam
  rankInner := rankInner
  rankOuter := rankOuter
  operatorInner := PrimaryTargetBounds.leftRadius nominal
  operatorOuter := PrimaryTargetBounds.rightRadius nominal
  index := CorrectionInitialization.CommonWindow.index h
  h_pos := outgoing.data.h_pos
  h_lt_half := outgoing.data.h_lt_half
  inner_pos := PrimaryTargetBounds.leftRadius_pos nominal
  inner_lt_outer := PrimaryTargetBounds.radii_ordered nominal
  operator_lt := PrimaryTargetBounds.radii_ordered nominal

theorem initialGeometry_gauge : initialGeometry.gauge = commonGauge :=
  ActualInitialCoherence.commonGauge_eq_similarity.symm

theorem initialGeometry_rank : initialGeometry.rank = rankData := rfl

theorem initial_realizes {ι} B
    particular
    (signed : ι → PeriodizedSignedParameters CyclePoint TorusInverse.Frequency) :
    CycleStateCoherence.Realizes initialGeometry
      (CycleParameters.ofGeometry ActualInitialization.geometry h
        (CorrectionInitialization.CommonWindow.index h) ActualInitialization.axial particular signed rankData)
      (commonContext B) := by
  refine ⟨initialGeometry_gauge.symm, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the actual wave insertions remain inputs. All seed overlap and
primitive regularity are supplied by the constructed initialization. -/
structure InitialCycleInput (B N0 N : ℕ)
    (p : ℕ → CycleParameters (ActualInitialization.Index B N0)) : Prop where
  realizes : ∀ j, CycleStateCoherence.Realizes initialGeometry (p j) (commonContext B)
  covariance_particular : ∀ j, let x := CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j
    ∀ i l, GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (SignedMeanGain.covarianceIncrement x.state.oscillation
        ((p j).particularVelocity x.coefficients (commonContext B) x.state) i l)
  covariance_signed : ∀ j, let x := CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j
    ∀ i l, GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (SignedMeanGain.covarianceIncrement ((p j).afterParticular x.coefficients (commonContext B) x.state).oscillation
        ((p j).signedVelocity x.coefficients (commonContext B) x.state) i l)
  waves : ∀ n ≥ N, ∀ m ≥ N, ∀ k,
    CorrectionInitialization.CommonWindow.index h n + k = CorrectionInitialization.CommonWindow.index h m →
    ∀ j, let x := CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j
      CycleStateCoherence.CycleWavesOn initialGeometry (p j) x.coefficients (commonContext B) x.state
        (overlap h standardRegion.carrier n m) n m k

noncomputable def initialCycleData {B N0 N : ℕ}
    {p : ℕ → CycleParameters (ActualInitialization.Index B N0)} (H : InitialCycleInput B N0 N p) :
    CycleData initialGeometry N (CorrectionInitialization.CommonWindow.gap h) p (commonContext B)
      (ActualInitialization.initialCycleState B N0) standardRegion where
  atlas := initialAtlas N
  index_eq := rfl
  realizes := H.realizes
  context := initial_context_overlap B N
  seed_state := initialized_overlap B N0 N
  seed_axis := by
    intro n hn m hm k hk x hx i
    have He := ActualInitialCoherence.initialized_alias_band B N0 n m k hk hx 0 i
    rw [ActualInitialCoherence.initialized_aliases] at He
    exact He
  primitive := ActualInitialCoherence.initialized_primitive B N0
  rank := by
    rw [initialGeometry_gauge, initialGeometry_rank]
    exact ActualInitialCoherence.rank_geometry_of_primitive B _ (ActualInitialCoherence.initialized_primitive B N0)
  covariance_particular := H.covariance_particular
  covariance_signed := H.covariance_signed
  waves := H.waves

/-! ## The actual increments and their single physical representatives -/

theorem Atlas.OverlapLaw.add {h d} {N Δ} {A : Atlas h N Δ}
    {U} {f g} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    A.OverlapLaw U d (f + g) := by
  intro n hn m hm k hk x hx
  change f n x + g n x = _
  rw [Hf n hn m hm k hk x hx, Hg n hn m hm k hk x hx]
  exact (mul_add _ _ _).symm

theorem Atlas.OverlapLaw.sub {h d} {N Δ} {A : Atlas h N Δ}
    {U} {f g} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    A.OverlapLaw U d (f - g) := by
  intro n hn m hm k hk x hx
  change f n x - g n x = _
  rw [Hf n hn m hm k hk x hx, Hg n hn m hm k hk x hx]
  exact (mul_sub _ _ _).symm

theorem Atlas.physical_add {h} {N Δ} (A : Atlas h N Δ)
    U d f g :
    A.physical U d (f + g) = A.physical U d f + A.physical U d g := by
  funext z
  by_cases hz : ∃ n, A.Valid U z n
  · simp [physical, dite_eq_left hz, Pi.add_apply, mul_add]
  · simp [physical, dite_eq_right hz, Pi.add_apply, zero_add]

noncomputable def initialStreamFamily (B N0 N : ℕ) :=
  (initialAtlas N).family ((initialTemporal_overlap B N0 N).add (initialRank_overlap B N0 N))

theorem initialStream_moving B N0 :
    GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (initialTemporalScalar B N0 + initialRankScalar B N0) :=
  MeanStateRegularity.MovingField.add (initialTemporal_moving B N0) (initialRank_moving B N0)

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

noncomputable def streamFamily (j : ℕ) :=
  D.atlas.family ((D.temporalScalar_overlap j).add (D.rankScalar_overlap j))

noncomputable def angularIncrementFamily (j : ℕ) :=
  D.atlas.family (((D.state_overlap (j+1)).angular).sub ((D.state_overlap j).angular))

noncomputable def pressureIncrementFamily (j : ℕ) :=
  D.atlas.family (((D.state_overlap (j+1)).pressure).sub ((D.state_overlap j).pressure))

theorem angularIncrement_native j :
    (D.angularIncrementFamily j).native =
      ((p j).temporalIncrement (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state).angular +
      ((p j).rankIncrement (CycleState.iterate p c seed j).coefficients c
        (CycleState.iterate p c seed j).state).angular := by
  change ((p j).next (CycleState.iterate p c seed j).coefficients c
    (CycleState.iterate p c seed j).state).mean.angular -
      (CycleState.iterate p c seed j).state.mean.angular = _
  rw [CycleParameters.next_mean]
  change (_ + _) + _ - _ = _
  abel

theorem angularIncrement_moving j :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.angularIncrementFamily j).native :=
  MeanStateRegularity.MovingField.sub (D.primitives (j+1)).mean.angular (D.primitives j).mean.angular

theorem pressureIncrement_moving
    (hseed : (VariableGaugeMean.reconstructState G.gauge c seed.state).pressure = seed.state.pressure)
    j :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.pressureIncrementFamily j).native :=
  MeanStateRegularity.MovingField.sub (D.pressure_moving hseed (j+1)) (D.pressure_moving hseed j)

theorem stream_moving j :
    GaugeMomentBalances.MovingField U G.inner G.outer (D.streamFamily j).native :=
  MeanStateRegularity.MovingField.add (D.temporal_moving j) (D.rank_moving j)

end CycleData

/-! ## Native quantitative adapters for the actual run -/

section RunJets

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (ActualInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p)

theorem angularIncrement_nativeJets j (hN : 1 ≤ N) {α}
    (HT : MeanIncrementBounds.IncrementBounds ActualInitialMean.strip α
      ((p j).temporalIncrement
        (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state))
    (HR : MeanIncrementBounds.IncrementBounds ActualInitialMean.strip α
      ((p j).rankIncrement
        (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state)) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).angularIncrementFamily j).native := by
  apply initial_nativeJets_of_class ((initialCycleData H).angularIncrement_moving j) _ N hN
  erw [CycleData.angularIncrement_native]
  exact HT.angular.add HR.angular

theorem pressureIncrement_nativeJets j (hN : 1 ≤ N) {α}
    (HC : WeightedClasses.MeanClass ActualInitialMean.strip α
      ((CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) (j+1)).state.pressure -
        (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state.pressure)) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).pressureIncrementFamily j).native := initial_nativeJets_of_class ((initialCycleData H).pressureIncrement_moving (show (VariableGaugeMean.reconstructState initialGeometry.gauge (commonContext B)
      (ActualInitialization.initialCycleState B N0).state).pressure =
      (ActualInitialization.initialCycleState B N0).state.pressure by
      rw [initialGeometry_gauge]
      rfl) j) HC N hN

end RunJets

/-! ## Actual Cartesian chart values and curls -/

theorem Atlas.field_on_chart {h d} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U d f)
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).field w = ChartScales.Q n ^ (-d) * f n
      (ActualMeanPotentialRealization.chartPoint
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n))
        (PhysicalCurlCovariance.polarCoordinates a j w)) := by
  have hc := ActualMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n)
    (Nat.sub_le _ _) hw
  rw [A.index_eq hn] at hc
  rw [(A.family H).field_eq n hn ht hu]
  change ChartScales.Q n ^ (-d) * f n (PhysicalMeanJetBounds.graph h n (A.gap n) w) = _
  rw [hc]

theorem Atlas.angular_field {h} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U (CoordinateAlgebra.A h) f)
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).angularField w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarVelocityMap a j
        (CyclePhysicalPrefixes.velocityMap G (![0, f n ·.1, 0])) w := by
  have hz := ActualMeanPotentialRealization.polarCoordinates_valid ha j hw
  change (A.family H).field w • PhysicalMeanJetBounds.angularVector
    (PhysicalGraphBounds.radialProjection w) = _
  rw [(A.field_on_chart H ha j n hn ht hu hw), ← (ActualMeanPotentialRealization.polarCoordinates_back ha j hw), ActualMeanPotentialRealization.angularVector_forward hz.1,
    ActualMeanPotentialRealization.polar_forward ha j _ hz]
  simp [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
    PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity,
    PhysicalResidualBridge.commonGraph, ActualMeanPotentialRealization.chartPoint,
    PhysicalResidualTZ.graphMapTZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, mul_zero, AxisymmetricResidual.pack, zero_smul, zero_add]
  simp [PhysicalCurlCovariance.polarCoordinates_forward ha j hz]

theorem Atlas.pressure_field {h} {N Δ} (A : Atlas h N Δ)
    {U} {f} (H : A.OverlapLaw U (2 * CoordinateAlgebra.A h) f)
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    (A.family H).field w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarPressureMap a j
        (CyclePhysicalPrefixes.pressureMap G (f n ·.1)) w := by
  rw [A.field_on_chart H ha j n hn ht hu hw]
  change ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) * _ =
    (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 * _
  congr 1
  rw [pow_two, ← rpow_add (ChartScales.Q_pos n)]
  congr 1
  ring

theorem Atlas.family_add_field {h d} {N Δ} (A : Atlas h N Δ)
    {U} {f g} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    (A.family (Hf.add Hg)).field = (A.family Hf).field + (A.family Hg).field := by
  funext w
  exact congrFun (A.physical_add U d f g) (PhysicalMeanJetBounds.physicalPoint h w)

theorem Atlas.family_add_angular {h d} {N Δ} (A : Atlas h N Δ)
    {U} {f g} (Hf : A.OverlapLaw U d f) (Hg : A.OverlapLaw U d g) :
    (A.family (Hf.add Hg)).angularField = (A.family Hf).angularField + (A.family Hg).angularField := by
  funext w
  simp [PhysicalMeanJetBounds.CoherentFamily.angularField, A.family_add_field Hf Hg,
    Pi.add_apply, add_smul]

theorem initialStream_angularField B N0 N :
    (initialStreamFamily B N0 N).angularField =
      (initialTemporalFamily B N0 N).angularField + (initialRankFamily B N0 N).angularField :=
  (initialAtlas N).family_add_angular (initialTemporal_overlap B N0 N) (initialRank_overlap B N0 N)

namespace CycleData

variable {ι : Type} {G : CycleStateCoherence.Geometry} {N Δ : ℕ}
    {p : ℕ → CycleParameters ι} {c : Context Point} {seed : CycleState ι}
    {U : LocalSignedRequest.SlowRegion (2 * G.h)} (D : CycleData G N Δ p c seed U)

theorem stream_angularField j :
    (D.streamFamily j).angularField = (D.temporalFamily j).angularField + (D.rankFamily j).angularField :=
  D.atlas.family_add_angular (D.temporalScalar_overlap j) (D.rankScalar_overlap j)

end CycleData

/-! ## Actual temporal-source and measured-debt class inputs -/

section SourceClasses

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (ActualInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p)

theorem cycleTemporal_class j {α}
    (HC : WeightedClasses.MeanClass ActualInitialMean.strip α
      (((p j).afterSigned
        (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state).axialResidual
        (commonContext B))) :
    WeightedClasses.MeanClass ActualInitialMean.strip α ((initialCycleData H).temporalFamily j).native := by
  let D := initialCycleData H
  have hg : (p j).gauge = commonGauge := (H.realizes j).gauge.trans initialGeometry_gauge
  have HP := (D.stage_primitives j).signed
  rw [hg] at HP
  have Hz := HP.axial_reconstructed (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length
    (by rw [← hg]; rfl)
  change WeightedClasses.MeanClass ActualInitialMean.strip α
    (VariableGaugeMean.temporalPotential (p j).gauge (p j).timeExponent (p j).commonIndex _ _)
  simp only [hg, ((H.realizes j).timeExponent : (p j).timeExponent = h), ((H.realizes j).index : (p j).commonIndex = CorrectionInitialization.CommonWindow.index h)]
  exact (VariableGaugeMean.meanClass_temporalStreamPotential standardRegion
      (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
      (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
      (div_pos (FinalSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
      (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
      outgoing.data.h_pos.le (fun n => le_max_right 1 (ChartScales.S n))
      (CorrectionInitialization.CommonWindow.index h) (CorrectionInitialization.CommonWindow.gap h)
      (CorrectionInitialization.CommonWindow.native_le_index_add h outgoing.data.h_pos.le)
      Hz.smooth Hz.periodic Hz.supported HC commonGauge.radial.frequency
      (fun _ => commonGauge.radial.radialDirection))

theorem cycleRank_class j {α}
    (HC : WeightedClasses.UnweightedClass ActualInitialMean.slowStrip α
      (debt (commonContext B)
        ((p j).afterTemporal
          (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
          (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state))) :
    WeightedClasses.MeanClass ActualInitialMean.strip α ((initialCycleData H).rankFamily j).native := by
  have hg : (p j).gauge = commonGauge := (H.realizes j).gauge.trans initialGeometry_gauge
  have hr : (p j).rank = rankData := (H.realizes j).rank.trans initialGeometry_rank
  have HG := ((initialCycleData H).stage_primitives j).rankGeometry
  rw [hg, hr] at HG
  change WeightedClasses.MeanClass ActualInitialMean.strip α (VariableGaugeMean.rankPotential (p j).gauge (p j).rank _ _)
  rw [hg, hr]
  exact (rankPotential_class (cL := FinalSlowBase.edgeExponent nominal / 4) (cR := 1)
      standardRegion commonGauge rankData (commonContext B) _
      (PrimaryTargetBounds.leftRadius_pos nominal)
      (div_pos (FinalSlowBase.edgeExponent_pos nominal) (by norm_num)) zero_lt_one
      (ChartScales.epsilon h) BaseContextAssembly.slowScale (ChartScales.epsilon_pos h)
      (ChartScales.epsilon_le_one h outgoing.data.h_pos.le) BaseContextAssembly.one_le_slowScale
      HG (rankData_parameters standardRegion.carrier) rankAmplitude_pos.ne'
      active_left_before_rank rank_before_active_right HC)

theorem cycleTemporal_nativeJets j (hN : 1 ≤ N) {α}
    (HC : WeightedClasses.MeanClass ActualInitialMean.strip α
      (((p j).afterSigned
        (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
        (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state).axialResidual
        (commonContext B))) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).temporalFamily j).native :=
  initial_nativeJets_of_class ((initialCycleData H).temporal_moving j) (cycleTemporal_class H j HC) N hN

theorem cycleRank_nativeJets j (hN : 1 ≤ N) {α}
    (HC : WeightedClasses.UnweightedClass ActualInitialMean.slowStrip α
      (debt (commonContext B)
        ((p j).afterTemporal
          (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).coefficients
          (commonContext B) (CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) j).state))) :
    PhysicalMeanJetBounds.NativeJets N standardRegion.carrier (h * α)
      ((initialCycleData H).rankFamily j).native :=
  initial_nativeJets_of_class ((initialCycleData H).rank_moving j) (cycleRank_class H j HC) N hN

end SourceClasses

/-! ## The combined mean stream realizes the literal two mean increments -/

theorem Atlas.stream_add_curl {h} {N Δ} (A : Atlas h N Δ)
    {U} (hU : IsOpen U) {f g}
    (Hf : A.OverlapLaw U (CoordinateAlgebra.A h - 1 / 2) f)
    (Hg : A.OverlapLaw U (CoordinateAlgebra.A h - 1 / 2) g)
    (hf : ∀ n ≥ N, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U))
    (hg : ∀ n ≥ N, ContDiffOn ℝ ∞ (g n) (PhysicalMeanDomain.slowDomain U))
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n (A.gap n) w).2.1 ∈ U)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl (A.family (Hf.add Hg)).angularField w =
      let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap G
        (ActualMeanPotentialRealization.meridional G (f n) + ActualMeanPotentialRealization.meridional G (g n))) w := by
  have hfg := ActualMeanPotentialRealization.coherent_angularField_germ ha j (A.family Hf) hU n hn ht hu hw
  have hgg := ActualMeanPotentialRealization.coherent_angularField_germ ha j (A.family Hg) hU n hn ht hu hw
  change (A.family Hf).angularField =ᶠ[𝓝 w] ActualMeanPotentialRealization.cartesianPotential a j
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - A.gap n)) (f n) at hfg
  change (A.family Hg).angularField =ᶠ[𝓝 w] ActualMeanPotentialRealization.cartesianPotential a j
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - A.gap n)) (g n) at hgg
  rw [A.index_eq hn] at hfg hgg
  have hA := hfg.add hgg
  change (A.family Hf).angularField + (A.family Hg).angularField =ᶠ[𝓝 w]
    ActualMeanPotentialRealization.cartesianPotential a j
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)) (f n) +
      ActualMeanPotentialRealization.cartesianPotential a j
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (A.index n)) (g n) at hA
  rw [← A.family_add_angular Hf Hg] at hA
  rw [PhysicalCurlCovariance.spatialCurl_congr hA]
  apply ActualMeanPotentialRealization.cartesianPotential_add_curl ha j _
    (rpow_pos_of_pos (ChartScales.Q_pos n) _) _ _ hw
  · have hc := ActualMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n) (Nat.sub_le _ _) hw
    rw [A.index_eq hn] at hc
    rw [hc]
    exact (hf n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)
  · have hc := ActualMeanPotentialRealization.chartPoint_eq_graph ha j h n (A.gap n) (Nat.sub_le _ _) hw
    rw [A.index_eq hn] at hc
    rw [hc]
    exact (hg n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)

theorem initialGauge_matches B n :
    ActualMeanPotentialRealization.GaugeMatches commonGauge (commonContext B)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n)) n := by
  rw [ActualInitialCoherence.commonGauge_eq_similarity]
  exact ActualMeanPotentialRealization.similarityGauge_matches h _ _ _ _ (commonContext B) n rfl

theorem initialStream_curl B N0 N n (hn : N ≤ n)
    {a} (ha : 0 < a) j {w}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((initialAtlas N).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl (initialStreamFamily B N0 N).angularField w =
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n))
        (CyclePhysicalPrefixes.meridionalComponents (ActualInitialCoherence.initialized B N0).mean n)) w := by
  unfold initialStreamFamily
  rw [(initialAtlas N).stream_add_curl standardRegion.isOpen
    (initialTemporal_overlap B N0 N) (initialRank_overlap B N0 N)
    (fun n _ => (initialTemporal_moving B N0).smooth n) (fun n _ => (initialRank_moving B N0).smooth n)
    ha j n hn ht hu hw]
  dsimp [initialAtlas, commonAtlas, initialTemporalScalar, initialRankScalar]
  change CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n))
    (ActualMeanPotentialRealization.meridional
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n))
        (VariableGaugeMean.temporalPotential commonGauge h (CorrectionInitialization.CommonWindow.index h)
          (commonContext B) (ActualInitialCoherence.primary B N0) n) +
      ActualMeanPotentialRealization.meridional
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n))
        (VariableGaugeMean.rankPotential commonGauge rankData (commonContext B)
          (ActualInitialCoherence.temporal B N0) n))) w = _
  rw [ActualMeanPotentialRealization.meridional_temporal commonGauge h
    (CorrectionInitialization.CommonWindow.index h) (commonContext B) (ActualInitialCoherence.primary B N0)
    _ n (initialGauge_matches B n),
    ActualMeanPotentialRealization.meridional_rank commonGauge rankData (commonContext B)
      (ActualInitialCoherence.temporal B N0) _ n (initialGauge_matches B n)]
  rw [← ActualMeanPotentialRealization.meridionalComponents_updated]
  have hi := ActualMeanPotentialRealization.initializedBands_mean commonGauge rankData h
    (CorrectionInitialization.CommonWindow.index h) (commonContext B)
    (activeLabels standardRegion B N0) (ActualInitialCoherence.pieces B N0)
    (ActualInitialCoherence.baseError B)
  change (ActualInitialCoherence.initialized B N0).mean = _ at hi
  rw [hi]
  rfl

theorem cycleStream_curl {B N0 N} {p}
    (H : InitialCycleInput B N0 N p) k n (hn : N ≤ n)
    {a} (ha : 0 < a) j {w}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((initialAtlas N).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ ActualMeanPotentialRealization.cartesianDomain a j) :
    SpatialCurl.spatialCurl ((initialCycleData H).streamFamily k).angularField w =
      let x := CycleState.iterate p (commonContext B) (ActualInitialization.initialCycleState B N0) k
      CyclePhysicalPrefixes.polarVelocityMap a j (CyclePhysicalPrefixes.velocityMap
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n))
        (CyclePhysicalPrefixes.meridionalComponents ((p k).temporalIncrement x.coefficients (commonContext B) x.state) n +
          CyclePhysicalPrefixes.meridionalComponents ((p k).rankIncrement x.coefficients (commonContext B) x.state) n)) w := by
  let D := initialCycleData H
  have hm : ActualMeanPotentialRealization.GaugeMatches (p k).gauge (commonContext B)
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CorrectionInitialization.CommonWindow.index h n)) n := by
    rw [((H.realizes k).gauge.trans initialGeometry_gauge : (p k).gauge = commonGauge)]
    exact initialGauge_matches B n
  have he := D.atlas.stream_add_curl standardRegion.isOpen (D.temporalScalar_overlap k) (D.rankScalar_overlap k)
    (fun n _ => (D.temporal_moving k).smooth n) (fun n _ => (D.rank_moving k).smooth n) ha j n hn ht hu hw
  dsimp [CycleData.temporalScalar, CycleData.rankScalar, D, initialCycleData,
    initialAtlas, commonAtlas, initialGeometry] at he
  rw [ActualMeanPotentialRealization.meridional_temporal (p k).gauge (p k).timeExponent
    (p k).commonIndex (commonContext B) _ _ n hm,
    ActualMeanPotentialRealization.meridional_rank (p k).gauge (p k).rank (commonContext B) _ _ n hm] at he
  simp [CycleParameters.temporalIncrement, CycleParameters.rankIncrement, (H.realizes k).axial] at he ⊢
  apply he

end NavierStokes.ActualMeanPhysicalData
