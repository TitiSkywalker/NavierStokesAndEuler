module

public import NavierStokes.VariableGaugeMean
public import NavierStokes.LocalPhysicalCopyBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Algebra.Order.Archimedean.Basic
open Real

@[expose] public section

/-!
# Physical jets of coherent mean fields

The graph below is the actual common-cover cylindrical graph, with slow order
`(T,Z)`.  It is identified with `VariableGaugeMean.physicalToChartTZ`, and its
derivative estimates are derived from the actual physical graph and radius map.
The final restriction is a single coherent physical field, not a sum over bands.
-/

noncomputable section

namespace NavierStokes.PhysicalMeanJetBounds

open Set Function Filter ProblemStatement PhysicalWaveSum LocalPhysicalCopyBounds
open scoped Topology ContDiff BigOperators

abbrev Point := PressureStream.Lift PhysicalGraphBounds.Plane

/-- The unscaled physical cylindrical point with the actual auxiliary graph. -/
noncomputable def physicalPoint (h : ℝ) (w : SpaceTime) : Point :=
  (PhysicalClassBounds.cartesianRadius (PhysicalGraphBounds.radialProjection w),
    ((1 - w.1, w.2 2), PhysicalGraphBounds.radialProfile (ChartScales.radialExponent h)
      (PhysicalGraphBounds.radialProjection w) + w.1 • PhysicalGraphBounds.timeDirection))

/-- A bounded-gap common-cover graph, in the mean-field coordinate order. -/
noncomputable def graph (h : ℝ) (n d : ℕ) : SpaceTime → Point :=
  PhysicalClassBounds.cylindricalMap ∘ commonLift h n d

theorem cartesianRadius_smul {c} (hc : 0 ≤ c) y :
    PhysicalClassBounds.cartesianRadius (c • y) = c * PhysicalClassBounds.cartesianRadius y := by
  unfold PhysicalClassBounds.cartesianRadius
  change sqrt ((c * y.1) ^ 2 + (c * y.2) ^ 2) = c * sqrt (y.1 ^ 2 + y.2 ^ 2)
  rw [show (c * y.1) ^ 2 + (c * y.2) ^ 2 = c ^ 2 * (y.1 ^ 2 + y.2 ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq hc]

theorem physicalToChartTZ_apply h n i (p : Point) :
    VariableGaugeMean.physicalToChartTZ h n i p =
      (MeanChartCompatibility.chartScale n * p.1,
        ((ChartScales.Q n ^ (-1 : ℝ) * p.2.1.1,
          ChartScales.Q n ^ (-CoordinateAlgebra.D h) * p.2.1.2),
          TemporalMeanUpdate.coverMap i p.2.2)) := rfl

/-- Exact identification with the variable-gauge mean chart.  The cover
index is the native index minus the actual common-cover gap. -/
theorem graph_eq_physicalToChartTZ h n d
    (hd : d ≤ ChartScales.nativeIndex h n) w :
    graph h n d w = VariableGaugeMean.physicalToChartTZ h n
      (ChartScales.nativeIndex h n - d) (physicalPoint h w) := by
  have hA := congrArg Prod.snd (commonLift_formula h n d hd w)
  change (CommonCoverSolve.coverPower d).symm (PhysicalGraphBounds.nativeGraph h n w) = _ at hA
  rw [graph, comp_apply, PhysicalClassBounds.cylindricalMap_commonLift,
    physicalToChartTZ_apply, physicalPoint]
  apply Prod.ext
  · change PhysicalClassBounds.cartesianRadius
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) • PhysicalGraphBounds.radialProjection w) = _
    exact cartesianRadius_smul (rpow_pos_of_pos (ChartScales.Q_pos n) _).le _
  · grind [rpow_neg_one, div_eq_mul_inv, MeanChartCompatibility.coverMap_eq_coverPower, CommonCoverSolve.coverPower_apply]

theorem graph_smoothAt {a b} (ha : 0 < a) h n d
    {w} (hw : PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b) :
    ContDiffAt ℝ ∞ (graph h n d) w := ((PhysicalClassBounds.cylindricalMap_smooth ha).contDiffAt
    ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds (PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hw))).comp w
      (commonLift_smoothAt h n d (PhysicalGraphBounds.scaledRadial_ne_zero
        (PhysicalGraphBounds.annulus_axisFree ha hw)))

/-! ## Selection of a comparable dyadic band -/

theorem Q_eq_half_pow n : ChartScales.Q n = (1 / 2 : ℝ) ^ n := by
  change (2 : ℝ) ^ (-(n : ℝ)) = _
  rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_natCast]
  simp [one_div, inv_pow]

theorem Q_add n k : ChartScales.Q (n + k) = ChartScales.Q n * ChartScales.Q k := by
  simp [Q_eq_half_pow, pow_add]

/-- Every sufficiently small positive physical scale has a comparable
band above any prescribed cutoff.  No summation over bands is introduced. -/
theorem exists_comparable_band N {q} (hq : 0 < q) (hsmall : q ≤ ChartScales.Q N) :
    ∃ n, N ≤ n ∧ q ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * q := by
  have hQN := ChartScales.Q_pos N
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hq hQN) ((div_le_one hQN).2 hsmall)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + k, Nat.le_add_right _ _, ?_, ?_⟩
  · rw [Q_add, Q_eq_half_pow k]
    exact (div_le_iff₀ hQN).1 hhi |>.trans_eq (mul_comm _ _)
  · have hh := (lt_div_iff₀ hQN).1 hlo
    rw [pow_succ] at hh
    rw [Q_add, Q_eq_half_pow k]
    linarith

/-! ## The local, nonoscillatory graph estimate -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem common_stripped_physical_bound_local {h a b}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    Δ m (g e A : ℝ) (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ n, 4 ≤ n → ∀ d, d ≤ Δ →
      ∀ w, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : LiftPoint → E, SmoothNear f (commonLift h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (f ∘ commonLift h n d) w‖ ≤
        C * q ^ (g - (PhysicalGraphBounds.graphLoss m + 1)) := by
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound (E := E) (b := b)
    hh hh1 ha Δ m g e A hA
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hB ht q hq hlo hhi f hf hD
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  rw [iteratedFDeriv_eq_of_eventuallyEq (he.comp_tendsto (commonLift_smoothAt h n d (PhysicalGraphBounds.scaledRadial_ne_zero (PhysicalGraphBounds.annulus_axisFree ha hB))).continuousAt) m]
  apply hb n hn d hd w hB ht q hq hlo hhi F hF
  intro i hi
  rw [← iteratedFDeriv_eq_of_eventuallyEq he i]
  exact hD i hi

noncomputable def bandField (h : ℝ) (n d : ℕ) (degree : ℝ) (f : Point → E) : SpaceTime → E :=
  fun w => (ChartScales.Q n ^ (-degree)) • f (graph h n d w)

noncomputable def loss (degree : ℝ) (m : ℕ) : ℝ :=
  PhysicalGraphBounds.graphLoss m + 1 + degree

/-- Actual cylindrical mean-field restriction.  Both graph stages are
differentiated using their proved jet bounds.  Raw input smoothness is local. -/
theorem bandField_jet_bound {h a b}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    Δ m (gain degree e A : ℝ) (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ n, 4 ≤ n → ∀ d, d ≤ Δ →
      ∀ w, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f : Point → E, SmoothNear f (graph h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (graph h n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (bandField h n d degree f) w‖ ≤
        C * q ^ (gain - loss degree m) := by
  obtain ⟨B, hB, hBj⟩ := PhysicalClassBounds.cylindricalMap_positiveJets (b := b) ha m
  let A' : ℝ := (m.factorial : ℝ) * A * B ^ m
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound_local (E := E) (b := b)
    hh hh1 ha Δ m (gain - degree) e A' hA'
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hD ht q hq hlo hhi f hf hG
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hD
  have hg : ContDiffOn ℝ ∞ (F ∘ PhysicalClassBounds.cylindricalMap)
      (PhysicalClassBounds.cylindricalDomain a b) :=
    hF.comp_contDiffOn (PhysicalClassBounds.cylindricalMap_smooth ha)
  let u : LiftPoint → E := fun x => (ChartScales.Q n ^ (-degree)) • F (PhysicalClassBounds.cylindricalMap x)
  rw [iteratedFDeriv_eq_of_eventuallyEq (show bandField h n d degree f =ᶠ[𝓝 w] u ∘ commonLift h n d by
      filter_upwards [he.comp_tendsto (graph_smoothAt ha h n d hD).continuousAt] with z hz
      exact congrArg ((ChartScales.Q n ^ (-degree)) • ·) hz) m]
  have hqN := ChartScales.Q_pos n
  have hSN := ChartScales.S_pos (show 1 ≤ n by omega)
  have hE : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F (graph h n d w)‖ ≤
      A * ChartScales.Q n ^ gain * ChartScales.S n ^ e := by
    intro i hi
    rw [← iteratedFDeriv_eq_of_eventuallyEq he i]
    exact hG i hi
  convert! (hb n hn d hd w hD ht q hq hlo hhi u (SmoothNear.of_open (PhysicalClassBounds.cylindricalDomain_open a b)
      (hg.const_smul _) hx : SmoothNear u (commonLift h n d w))) (show ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (commonLift h n d w)‖ ≤
      A' * ChartScales.Q n ^ (gain - degree) * ChartScales.S n ^ e by
      intro i hi
      change ‖iteratedFDeriv ℝ i (fun x => (ChartScales.Q n ^ (-degree)) •
        (F ∘ PhysicalClassBounds.cylindricalMap) x) (commonLift h n d w)‖ ≤ _
      simp only [iteratedFDeriv_const_smul_apply' ((hg.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)), norm_smul (ChartScales.Q n ^ (-degree)) (iteratedFDeriv ℝ i (F ∘ PhysicalClassBounds.cylindricalMap) (commonLift h n d w)), norm_of_nonneg (rpow_pos_of_pos hqN (-degree)).le]
      calc
        _ ≤ ChartScales.Q n ^ (-degree) * ((m.factorial : ℝ) *
            (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m) :=
          mul_le_mul_of_nonneg_left ((PhysicalClassBounds.composition_jet_bound hF
              (PhysicalClassBounds.cylindricalDomain_open a b) (PhysicalClassBounds.cylindricalMap_smooth ha)
              hx m (by positivity : 0 ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) hB hE (hBj _ hx)) i hi) (rpow_pos_of_pos hqN _).le
        _ = _ := by dsimp [A']; rw [rpow_sub hqN, rpow_neg hqN.le]; ring) using 1
  congr 2
  unfold loss
  ring

/-! ## The actual normalized slow coordinate -/

theorem graph_slow h n d w :
    (graph h n d w).2.1 =
      ((1 - w.1) / ChartScales.Q n, ChartScales.Q n ^ (-CoordinateAlgebra.D h) * w.2 2) := by
  rw [graph, comp_apply, PhysicalClassBounds.cylindricalMap_commonLift]

theorem graph_slow_continuous h n d :
    Continuous (fun w => (graph h n d w).2.1) := by
  simp_rw [graph_slow]
  exact ((continuous_const.sub continuous_fst).div_const _).prodMk
    (continuous_const.mul ((AxisymmetricFields.projection 2).continuous.comp continuous_snd))

theorem graph_radius h n d w :
    (graph h n d w).1 = PolarCharts.radius (PhysicalGraphBounds.scaledRadial n w) := by
  rw [graph, comp_apply, PhysicalClassBounds.cylindricalMap_commonLift]
  rfl

theorem graph_time_pos h n d {w} (hw : w ∈ preterminal) :
    0 < (graph h n d w).2.1.1 := by simpa [graph_slow, div_pos, sub_pos, ChartScales.Q_pos]

theorem graph_q_eq {h} (hh : 0 < h) (hh1 : h < 1 / 2) n d
    {w} (hw : w ∈ preterminal) :
    SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1 = physicalQ h w / ChartScales.Q n := by
  have physicalQ_eq (h : ℝ) (w : SpaceTime) :
      physicalQ h w = SimilarityCoordinates.coordinateQ (2 * h) (1 - w.1, w.2 2) := rfl
  rw [graph_slow, physicalQ_eq]
  simpa [(by rw [rpow_neg (ChartScales.Q_pos n).le, inv_rpow (ChartScales.Q_pos n).le] : ChartScales.Q n ^ (-CoordinateAlgebra.D h) = (ChartScales.Q n)⁻¹ ^ CoordinateAlgebra.D h), div_eq_mul_inv, mul_comm] using (SimilarityHomogeneity.coordinateQ_scale_h (z := w.2 2) hh hh1
      (inv_pos.2 (ChartScales.Q_pos n)) (sub_pos.2 hw))

theorem graph_length_pos {h} (hh : 0 < h) (hh1 : h < 1 / 2) n d
    {w} (hw : w ∈ preterminal) :
    0 < VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 := by grind [VariableGaugeMean.qLength_pos, graph_time_pos]

theorem graph_length_continuousAt {h} (hh : 0 < h) (hh1 : h < 1 / 2) n d
    {w} (hw : w ∈ preterminal) :
    ContinuousAt (fun z => VariableGaugeMean.qLength (2 * h) (graph h n d z).2.1) w := ((VariableGaugeMean.qLength_contDiffOn (by linarith : 0 < 2 * h)
      (by linarith : 2 * h < 1)).contDiffAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds (graph_time_pos h n d hw)) : ContDiffAt ℝ ∞ (VariableGaugeMean.qLength (2 * h)) (graph h n d w).2.1).continuousAt.tendsto.comp ((graph_slow_continuous h n d).continuousAt : Tendsto (fun z : SpaceTime => (graph h n d z).2.1) (𝓝 w)
      (𝓝 (graph h n d w).2.1))

theorem graph_length_bounds {h} (hh : 0 < h) (hh1 : h < 1 / 2) n d
    {w} (hw : w ∈ preterminal)
    (hlo : physicalQ h w / 2 ≤ ChartScales.Q n) (hhi : ChartScales.Q n ≤ 2 * physicalQ h w) :
    1 / 2 ≤ VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 ∧
      VariableGaugeMean.qLength (2 * h) (graph h n d w).2.1 ≤ 2 := by
  have hQ := ChartScales.Q_pos n
  have hq := physicalQ_pos hh hh1 hw
  change 1 / 2 ≤ sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1) ∧ _
  rw [graph_q_eq hh hh1 n d hw]
  constructor
  · exact (le_sqrt (by norm_num) (by positivity)).2 (by norm_num; exact (show (1 / 4 : ℝ) ≤ physicalQ h w / ChartScales.Q n by
      apply (le_div_iff₀ hQ).2
      linarith))
  · change sqrt (SimilarityCoordinates.coordinateQ (2 * h) (graph h n d w).2.1) ≤ 2
    rw [graph_q_eq hh hh1 n d hw]
    exact (sqrt_le_left (by norm_num)).2 (by norm_num; exact (show physicalQ h w / ChartScales.Q n ≤ (4 : ℝ) by
        apply (div_le_iff₀ hQ).2
        linarith))

/-! ## One physical field represented in all valid bands -/

/-- Exact chart coherence for the same physical lifted field.  The data do
not define a sum of band fields and contain no physical derivative estimate. -/
structure CoherentFamily (h degree : ℝ) (N Δ : ℕ) (U : Set PhysicalGraphBounds.Plane)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  native : ℕ → Point → E
  physical : Point → E
  gap : ℕ → ℕ
  gap_le : ∀ n ≥ N, gap n ≤ Δ
  gap_native : ∀ n ≥ N, gap n ≤ ChartScales.nativeIndex h n
  coherent : ∀ n ≥ N, ∀ z : Point, 0 < z.2.1.1 →
    (VariableGaugeMean.physicalToChartTZ h n (ChartScales.nativeIndex h n - gap n) z).2.1 ∈ U →
    physical z = (ChartScales.Q n ^ (-degree)) •
      native n (VariableGaugeMean.physicalToChartTZ h n (ChartScales.nativeIndex h n - gap n) z)

noncomputable def CoherentFamily.field {h degree : ℝ} {N Δ : ℕ} {U : Set PhysicalGraphBounds.Plane}
    (D : CoherentFamily h degree N Δ U E) : SpaceTime → E := D.physical ∘ physicalPoint h

variable {h degree a b : ℝ} {N Δ : ℕ} {U : Set PhysicalGraphBounds.Plane}

theorem CoherentFamily.field_eq (D : CoherentFamily h degree N Δ U E)
    n (hn : N ≤ n) {w} (hw : w ∈ preterminal)
    (hU : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.field w = bandField h n (D.gap n) degree (D.native n) w := by
  simpa [field, comp_apply, bandField,
    ← graph_eq_physicalToChartTZ h n (D.gap n) (D.gap_native n hn)] using (D.coherent n hn (physicalPoint h w) (sub_pos.2 hw)
        (by simpa [← graph_eq_physicalToChartTZ h n (D.gap n) (D.gap_native n hn)] using hU))

theorem CoherentFamily.field_germ (D : CoherentFamily h degree N Δ U E)
    (hU : IsOpen U) n (hn : N ≤ n) {w} (hw : w ∈ preterminal)
    (hu : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.field =ᶠ[𝓝 w] bandField h n (D.gap n) degree (D.native n) := by
  filter_upwards [preterminal_open.mem_nhds hw,
    (graph_slow_continuous h n (D.gap n)).continuousAt (hU.mem_nhds hu)] with y hy hys
  exact D.field_eq n hn hy hys

/-- Supported native coefficients, stated for an arbitrary normed target.
For real-valued coefficients this is the actual `SupportedGauge` condition. -/
def NativeSupport (h a b : ℝ) (N : ℕ) (U : Set PhysicalGraphBounds.Plane)
    (f : ℕ → Point → E) : Prop :=
  ∀ n ≥ N, ∀ z, z.2.1 ∈ U → f n z ≠ 0 →
    z.1 ∈ Icc (VariableGaugeMean.qLength (2 * h) z.2.1 * a)
      (VariableGaugeMean.qLength (2 * h) z.2.1 * b)

theorem CoherentFamily.native_ratio_on_tsupport (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hU : IsOpen U)
    (hs : NativeSupport h a b N U D.native) n (hn : N ≤ n)
    {w} (hw : w ∈ preterminal) (hu : (graph h n (D.gap n) w).2.1 ∈ U)
    (hts : w ∈ tsupport D.field) :
    (graph h n (D.gap n) w).1 /
      VariableGaugeMean.qLength (2 * h) (graph h n (D.gap n) w).2.1 ∈ Icc a b := by
  let V : Set SpaceTime := preterminal ∩ (fun y => (graph h n (D.gap n) y).2.1) ⁻¹' U
  apply closed_property_on_tsupport (preterminal_open.inter (hU.preimage (graph_slow_continuous h n (D.gap n))) : IsOpen V) (show w ∈ V from ⟨hw, hu⟩) (((fun h (n d : ℕ) ↦ show Continuous (fun w => (graph h n d w).1) by
        simp_rw [graph_radius]
        exact PolarCharts.radius_continuous.comp (PhysicalGraphBounds.scaledRadial n).continuous) h n (D.gap n)).continuousAt.div
      (graph_length_continuousAt hh hh1 n (D.gap n) hw) (graph_length_pos hh hh1 n (D.gap n) hw).ne') isClosed_Icc ?_ hts
  intro y hy hne
  have hb := hs n hn _ hy.2 (show D.native n (graph h n (D.gap n) y) ≠ 0 by
      intro he
      apply hne
      rw [D.field_eq n hn hy.1 hy.2, bandField, he, smul_zero])
  have hA := graph_length_pos hh hh1 n (D.gap n) hy.1
  exact ⟨(le_div_iff₀ hA).2 (by simpa [mul_comm] using hb.1),
    (div_le_iff₀ hA).2 (by simpa [mul_comm] using hb.2)⟩

/-- Native moving-annulus support gives a fixed Cartesian chart annulus
at every supported physical point with a comparable band. -/
theorem CoherentFamily.annulus_on_tsupport (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b) (hU : IsOpen U)
    (hs : NativeSupport h a b N U D.native) n (hn : N ≤ n)
    {w} (hw : w ∈ preterminal) (hu : (graph h n (D.gap n) w).2.1 ∈ U)
    (hlo : physicalQ h w / 2 ≤ ChartScales.Q n) (hhi : ChartScales.Q n ≤ 2 * physicalQ h w)
    (hts : w ∈ tsupport D.field) :
    PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus (a / 4) (2 * b) := by
  have hA := D.native_ratio_on_tsupport hh hh1 hU hs n hn hw hu hts
  have hB := graph_length_pos hh hh1 n (D.gap n) hw
  have hC := graph_length_bounds hh hh1 n (D.gap n) hw hlo hhi
  have hE := (le_div_iff₀ hB).1 hA.1
  have hD := (div_le_iff₀ hB).1 hA.2
  have haR : a / 2 ≤ (graph h n (D.gap n) w).1 := by
    nlinarith only [hC.1, hh, hh1, ha, hab, hs, hn, hw, hu, hlo, hhi, hts, hA, hB, hC, hE, hD]
  have hbR : (graph h n (D.gap n) w).1 ≤ 2 * b := by
    nlinarith [hC.2]
  rw [graph_radius] at haR hbR
  refine ⟨?_, ?_⟩
  · grind [Metric.mem_closedBall, dist_zero_right, PolarCharts.norm_le_radius]
  · grind [PolarCharts.radius_le_two_norm]

/-- Band-independent native jets after absorbing the actual flat weight. -/
def NativeJets (N : ℕ) (U : Set PhysicalGraphBounds.Plane) (gain : ℝ)
    (f : ℕ → Point → E) : Prop :=
  ∀ m, ∃ A, 0 ≤ A ∧ ∃ e, ∀ n ≥ N, ∀ z, z.2.1 ∈ U → ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (f n) z‖ ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e

/-! ## The local mean-class consumer -/

theorem NativeJets.of_localBandJets {h α} {N} {U}
    {ε L} {f : ℕ → Point → E}
    (hj : PhysicalMeanDomain.LocalBandJets U ε L α f)
    (hε : ∀ n ≥ N, ε n = ChartScales.epsilon h n)
    (hL0 : ∀ n ≥ N, 0 ≤ L n) {C} {p} (hC : 1 ≤ C)
    (hL : ∀ n ≥ N, L n ≤ C * ChartScales.S n ^ p) :
    NativeJets N U (h * α) f := by
  intro m
  obtain ⟨A, hA, e, hb⟩ := hj m
  refine ⟨A * C ^ e, mul_nonneg hA (pow_nonneg (zero_le_one.trans hC) _), p * e, ?_⟩
  intro n hn x hx j hjm
  have hQ := ChartScales.Q_pos n
  have hB : ε n ^ α = ChartScales.Q n ^ (h * α) := by
    rw [hε n hn, ChartScales.epsilon, ← rpow_mul (ChartScales.Q_pos n).le]
  calc
    _ ≤ A * ε n ^ α * L n ^ e := hb n x hx j hjm
    _ ≤ A * ε n ^ α * (C * ChartScales.S n ^ p) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hL0 n hn) (hL n hn) e)
        (mul_nonneg hA (by rw [hB]; positivity))
    _ = _ := by rw [hB, mul_pow, ← pow_mul]; ring

/-- The open physical region on which the local native hypotheses imply
smoothness, including the zero neighborhood at the spatial axis. -/
noncomputable def physicalDomain (h : ℝ) (N : ℕ) : Set SpaceTime :=
  {w | w ∈ preterminal ∧ physicalQ h w < ChartScales.Q N}

@[simp] theorem loss_velocity h m :
    loss (CoordinateAlgebra.A h) m = PhysicalGraphBounds.graphLoss m + 1 + CoordinateAlgebra.A h := rfl

@[simp] theorem loss_stream h m :
    loss (CoordinateAlgebra.A h - 1 / 2) m = PhysicalGraphBounds.graphLoss m + 1 + h := by
  unfold loss CoordinateAlgebra.A
  ring

@[simp] theorem loss_pressure h m :
    loss (2 * CoordinateAlgebra.A h) m = PhysicalGraphBounds.graphLoss m + 1 + 2 * CoordinateAlgebra.A h := rfl

/-! ## The actual Cartesian angular frame -/

/-- The Cartesian unit angular direction, with the usual totalized value
at the axis.  Axis regularity below comes from the supported coefficient. -/
noncomputable def angularVector (y : PhysicalGraphBounds.Plane) : Space :=
  (-y.2 / PhysicalClassBounds.cartesianRadius y) • coordinateVector 0 +
    (y.1 / PhysicalClassBounds.cartesianRadius y) • coordinateVector 1

theorem angularVector_smooth :
    ContDiffOn ℝ ∞ angularVector {y | y ≠ 0} := by
  have hr := PhysicalClassBounds.cartesianRadius_smooth
  have hn : ∀ y, y ≠ 0 →
      PhysicalClassBounds.cartesianRadius y ≠ 0 := by
    intro y hy
    exact (sqrt_pos.2 (PhysicalGraphBounds.sum_sq_pos hy)).ne'
  exact (((contDiffOn_snd.neg).div hr hn).smul contDiffOn_const).add
    ((contDiffOn_fst.div hr hn).smul contDiffOn_const)

/-- A local Leibniz estimate for scalar multiplication, including order
zero.  It uses actual Fréchet tensors on the supplied open set. -/
theorem smul_jet_bound {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U} (hU : IsOpen U) {f : D → ℝ} {g : D → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z} (hz : z ∈ U)
    {m j} (hj : j ≤ m) {A B} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfa : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f x • g x) z‖ ≤ (2 : ℝ) ^ m * A * B := by
  have hC := norm_iteratedFDerivWithin_smul_le hf hg hU.uniqueDiffOn hz
    (n := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  simp [iteratedFDerivWithin_of_isOpen _ hU hz] at hC
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖ := hC
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfa i ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hj))
          (Nat.cast_nonneg _))
        (hgb (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (2 : ℝ) ^ j * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ (2 : ℝ) ^ m * A * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA) hB

theorem angularVector_lift_smooth {a b} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (angularVector ∘ PhysicalGraphBounds.liftXY)
      (PhysicalClassBounds.cylindricalDomain a b) :=
  angularVector_smooth.comp PhysicalGraphBounds.liftXY.contDiff.contDiffOn
    (fun _ hx => PhysicalClassBounds.cylindricalDomain_axisFree ha hx)

/-- This is the direct angular vector when `degree = A h`, and the
azimuthal stream potential when `degree = A h - 1/2`. -/
noncomputable def bandAngularField (h : ℝ) (n d : ℕ) (degree : ℝ)
    (f : Point → ℝ) : VelocityField :=
  fun w => bandField h n d degree f w • angularVector (PhysicalGraphBounds.radialProjection w)

/-- The actual angular direction is incorporated before estimating the
physical graph.  Thus it incurs no additional power loss. -/
theorem bandAngularField_jet_bound {h a b}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    Δ m (gain degree e A : ℝ) (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ n, 4 ≤ n → ∀ d, d ≤ Δ →
      ∀ w, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b → |w.1| ≤ 1 →
      ∀ q, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ f, SmoothNear f (graph h n d w) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i f (graph h n d w)‖ ≤
        A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) →
      ‖iteratedFDeriv ℝ m (bandAngularField h n d degree f) w‖ ≤
        C * q ^ (gain - loss degree m) := by
  obtain ⟨B, hB, hBj⟩ := PhysicalClassBounds.cylindricalMap_positiveJets (b := b) ha m
  obtain ⟨V, hV, hVj⟩ := (fun {a b : ℝ} (ha : 0 < a) m ↦ show ∃ B, 1 ≤ B ∧ ∀ x ∈ PhysicalClassBounds.cylindricalDomain a b, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (angularVector ∘ PhysicalGraphBounds.liftXY) x‖ ≤ B by
      obtain ⟨B, hB, hb⟩ := PhysicalGraphBounds.compact_jet_bound
        isOpen_ne angularVector_smooth
        (PhysicalGraphBounds.isCompact_annulus (a / 2) (b + 1))
        (PhysicalGraphBounds.annulus_axisFree (half_pos ha)) m
      refine ⟨B, hB, ?_⟩
      intro x hx j hj
      exact (PhysicalGraphBounds.norm_jet_comp_linear isOpen_ne
        angularVector_smooth PhysicalGraphBounds.liftXY (PhysicalClassBounds.cylindricalDomain_axisFree ha hx) j).trans
        ((mul_le_mul (hb j hj _ (show PhysicalGraphBounds.liftXY x ∈ PhysicalGraphBounds.annulus (a / 2) (b + 1) by
            refine ⟨?_, hx.1.le⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.le))
          (pow_le_one₀ (norm_nonneg _) PhysicalGraphBounds.norm_liftXY_le)
          (by positivity) (zero_le_one.trans hB)).trans_eq (mul_one B))) (b := b) ha m
  let A' : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) * A * B ^ m) * V
  obtain ⟨C, hC, hb⟩ := common_stripped_physical_bound_local (E := Space) (b := b)
    hh hh1 ha Δ m (gain - degree) e A' (show 0 ≤ A' by dsimp [A']; positivity)
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hD ht q hq hlo hhi f hf hE
  obtain ⟨F, hF, he⟩ := hf.exists_global_germ
  have hx := PhysicalClassBounds.commonLift_mem_cylindricalDomain ha h n d w hD
  have hg : ContDiffOn ℝ ∞ (F ∘ PhysicalClassBounds.cylindricalMap)
      (PhysicalClassBounds.cylindricalDomain a b) :=
    hF.comp_contDiffOn (PhysicalClassBounds.cylindricalMap_smooth ha)
  let v : LiftPoint → Space := fun x => F (PhysicalClassBounds.cylindricalMap x) •
    angularVector (PhysicalGraphBounds.liftXY x)
  have hv : ContDiffOn ℝ ∞ v (PhysicalClassBounds.cylindricalDomain a b) :=
    hg.smul (angularVector_lift_smooth ha)
  let u : LiftPoint → Space := fun x => (ChartScales.Q n ^ (-degree)) • v x
  have angularVector_scaledRadial (n : ℕ) (w : SpaceTime) :
      angularVector (PhysicalGraphBounds.scaledRadial n w) =
        angularVector (PhysicalGraphBounds.radialProjection w) := (fun {c : ℝ} hc y ↦ show angularVector (c • y) = angularVector y by
            unfold angularVector
            rw [cartesianRadius_smul hc.le]
            simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            rw [(show -(c * y.2) / (c * PhysicalClassBounds.cartesianRadius y) =
                -y.2 / PhysicalClassBounds.cartesianRadius y by rw [neg_mul_eq_mul_neg, mul_div_mul_left _ _ hc.ne']), mul_div_mul_left _ _ hc.ne']) (rpow_pos_of_pos (ChartScales.Q_pos n) _) _
  rw [iteratedFDeriv_eq_of_eventuallyEq (show bandAngularField h n d degree f =ᶠ[𝓝 w] u ∘ commonLift h n d by
      filter_upwards [he.comp_tendsto (graph_smoothAt ha h n d hD).continuousAt] with z hz
      change (ChartScales.Q n ^ (-degree) * f (graph h n d z)) •
        angularVector (PhysicalGraphBounds.radialProjection z) =
          ChartScales.Q n ^ (-degree) • (F (graph h n d z) •
            angularVector (PhysicalGraphBounds.liftXY (commonLift h n d z)))
      rw [PhysicalClassBounds.liftXY_commonLift, angularVector_scaledRadial]
      change f (graph h n d z) = F (graph h n d z) at hz
      simp [hz, smul_smul]) m]
  have hqN := ChartScales.Q_pos n
  have hSN := ChartScales.S_pos (show 1 ≤ n by omega)
  convert! (hb n hn d hd w hD ht q hq hlo hhi u (SmoothNear.of_open (PhysicalClassBounds.cylindricalDomain_open a b)
      (hv.const_smul _) hx : SmoothNear u (commonLift h n d w))) (show ∀ i ≤ m, ‖iteratedFDeriv ℝ i u (commonLift h n d w)‖ ≤
      A' * ChartScales.Q n ^ (gain - degree) * ChartScales.S n ^ e by
      intro i hi
      change ‖iteratedFDeriv ℝ i ((ChartScales.Q n ^ (-degree)) • v ·)
        (commonLift h n d w)‖ ≤ _
      simp only [iteratedFDeriv_const_smul_apply' ((hv.contDiffAt ((PhysicalClassBounds.cylindricalDomain_open a b).mem_nhds hx)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)), norm_smul (ChartScales.Q n ^ (-degree)) (iteratedFDeriv ℝ i v (commonLift h n d w)), norm_of_nonneg (rpow_pos_of_pos hqN (-degree)).le]
      calc
        _ ≤ ChartScales.Q n ^ (-degree) * ((2 : ℝ) ^ m * ((m.factorial : ℝ) *
            (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m) * V) :=
          mul_le_mul_of_nonneg_left (smul_jet_bound (PhysicalClassBounds.cylindricalDomain_open a b)
              hg (angularVector_lift_smooth ha) hx hi
              (by positivity : 0 ≤ (m.factorial : ℝ) *
                (A * ChartScales.Q n ^ gain * ChartScales.S n ^ e) * B ^ m)
              (zero_le_one.trans hV) (PhysicalClassBounds.composition_jet_bound hF
                  (PhysicalClassBounds.cylindricalDomain_open a b) (PhysicalClassBounds.cylindricalMap_smooth ha)
                  hx m (show 0 ≤ A * ChartScales.Q n ^ gain * ChartScales.S n ^ e by positivity) hB (show ∀ i ≤ m, ‖iteratedFDeriv ℝ i F (graph h n d w)‖ ≤
                    A * ChartScales.Q n ^ gain * ChartScales.S n ^ e by
                      intro i hi
                      rw [← iteratedFDeriv_eq_of_eventuallyEq he i]
                      exact hE i hi) (hBj _ hx)) (hVj _ hx)) (rpow_pos_of_pos hqN _).le
        _ = _ := by dsimp [A']; rw [rpow_sub hqN, rpow_neg hqN.le]; ring) using 1
  congr 2
  unfold loss
  ring

/-- The actual Cartesian vector associated with the coherent scalar
field.  The formula applies both to angular velocity and stream potential. -/
noncomputable def CoherentFamily.angularField (D : CoherentFamily h degree N Δ U ℝ) : VelocityField :=
  fun w => D.field w • angularVector (PhysicalGraphBounds.radialProjection w)

theorem CoherentFamily.angularField_germ (D : CoherentFamily h degree N Δ U ℝ)
    (hU : IsOpen U) n (hn : N ≤ n) {w} (hw : w ∈ preterminal)
    (hu : (graph h n (D.gap n) w).2.1 ∈ U) :
    D.angularField =ᶠ[𝓝 w] bandAngularField h n (D.gap n) degree (D.native n) := by
  filter_upwards [D.field_germ hU n hn hw hu] with z hz
  exact congrArg (· • angularVector (PhysicalGraphBounds.radialProjection z)) hz

theorem CoherentFamily.angularField_zero_germ (D : CoherentFamily h degree N Δ U ℝ)
    {w} (hw : w ∉ tsupport D.field) :
    D.angularField =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with z hz
  change D.field z = 0 at hz
  change D.field z • _ = _
  simp [hz, zero_smul]

/-! ## Genuine moving-weight mean classes -/

/-- The existing moving two-edge mean class supplies the native input
jets.  The only extra regularity is the genuine supported extension across
the edges, on the valid slow region. -/
theorem NativeJets.of_movingMeanClass {h α a b cL cR}
    (R : LocalSignedRequest.SlowRegion (2 * h)) ha
    hcL hcR ε L
    hε hεone hL
    {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain R.carrier))
    (hs : ∀ n, VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength (2 * h))
      R.carrier (f n))
    (hclass : WeightedClasses.MeanClass
      (LocalSignedRequest.movingStripData R a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    N (hεnative : ∀ n ≥ N, ε n = ChartScales.epsilon h n)
    {C} {p} (hC : 1 ≤ C) (hpoly : ∀ n ≥ N, L n ≤ C * ChartScales.S n ^ p) :
    NativeJets N R.carrier (h * α) f :=
  of_localBandJets
    (VariableGaugeMean.meanClass_moving_localBandJets R ha hcL hcR ε L hε hεone hL hf hs hclass)
    hεnative (fun n _ => zero_le_one.trans (hL n)) hC hpoly

/-! ## Coherence of the actual reconstructed pressure and stream -/

end NavierStokes.PhysicalMeanJetBounds
