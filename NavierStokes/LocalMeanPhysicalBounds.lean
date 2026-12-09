module

public import NavierStokes.PhysicalStageSupport
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-!
# Physical mean estimates on the actual normalized slow region

The comparable band satisfies `q ≤ Q_n < 2q`. Its normalized slow scale
therefore lies strictly in `(1/2, 2)`. The estimates below use that actual
open region and a genuine local equality with the selected band field.
The field itself is the existing coherent physical field, not a band sum.
-/

noncomputable section

namespace NavierStokes.LocalMeanPhysicalBounds

open Set Function Filter ProblemStatement PhysicalWaveSum LocalPhysicalCopyBounds
open PhysicalMeanJetBounds
open scoped Topology ContDiff BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h degree a b : ℝ} {N Δ : ℕ} {U : Set PhysicalGraphBounds.Plane}

/-- Band selection gives an actual field germ on the original native
region, even when the physical point lies on a band-selection boundary. -/
theorem exists_field_germ (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    {w} (hw : w ∈ preterminal) (hsmall : physicalQ h w ≤ ChartScales.Q N) :
    ∃ n, N ≤ n ∧ physicalQ h w ≤ ChartScales.Q n ∧
      ChartScales.Q n < 2 * physicalQ h w ∧
      (graph h n (D.gap n) w).2.1 ∈ U ∧
      D.field =ᶠ[𝓝 w] bandField h n (D.gap n) degree (D.native n) := by
  obtain ⟨n, hn, hqn, hnq⟩ := exists_comparable_band N (physicalQ_pos hh hh1 hw) hsmall
  have hu := hcover (PhysicalStageSupport.comparable_graph_mem hh hh1 n (D.gap n) hw hqn hnq)
  exact ⟨n, hn, hqn, hnq, hu, D.field_germ hU n hn hw hu⟩

/-- The original physical loss holds on the smaller, actual native region. -/
theorem field_jet_bound (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain} (hj : NativeJets N U gain D.native)
    m : ∃ C, 0 ≤ C ∧ ∀ w, w ∈ preterminal → |w.1| ≤ 1 →
      physicalQ h w ≤ ChartScales.Q N →
      ‖iteratedFDeriv ℝ m D.field w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨A, hA, e, hE⟩ := hj m
  obtain ⟨C, hC, hb⟩ := bandField_jet_bound (E := E) (b := 2 * b)
    hh.le hh1.le (div_pos ha (by norm_num : (0 : ℝ) < 4)) Δ m gain degree e A hA
  refine ⟨C, hC, ?_⟩
  intro w hw ht hB
  have hq := physicalQ_pos hh hh1 hw
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := exists_field_germ D hh hh1 hU hcover hw hB
    have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
    have hD := D.annulus_on_tsupport hh hh1 ha hab hU hs n hn hw hu hlo hnq.le hts
    rw [iteratedFDeriv_eq_of_eventuallyEq he m]
    apply hb n (hN.trans hn) (D.gap n) (D.gap_le n hn) w hD ht
      (physicalQ h w) hq hlo hnq.le (D.native n)
    · exact SmoothNear.of_open (PhysicalMeanDomain.slowDomain_open hU) (hsm n hn) hu
    · intro j hjm
      simpa [Real.rpow_natCast] using hE n hn _ hu j hjm
  · rw [jet_zero_off_tsupport _ _ hts, norm_zero]
    positivity

theorem field_smoothAt (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {w} (hw : w ∈ preterminal)
    (hsmall : physicalQ h w ≤ ChartScales.Q N) : ContDiffAt ℝ ∞ D.field w := by
  by_cases hts : w ∈ tsupport D.field
  · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := exists_field_germ D hh hh1 hU hcover hw hsmall
    exact ((((hsm n hn).contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hu)).comp w (graph_smoothAt (div_pos ha (by norm_num : (0 : ℝ) < 4)) h n
        (D.gap n) (D.annulus_on_tsupport hh hh1 ha hab hU hs n hn hw hu (show physicalQ h w / 2 ≤ ChartScales.Q n by
            have := physicalQ_pos hh hh1 hw
            linarith) hnq.le hts))).const_smul (ChartScales.Q n ^ (-degree))).congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hts)

theorem field_smooth (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) :
    ContDiffOn ℝ ∞ D.field (physicalDomain h N) := by
  intro w hw
  exact (field_smoothAt D hh hh1 ha hab hU hcover hsm hs hw.1 hw.2.le).contDiffWithinAt

theorem angularField_smooth (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) :
    ContDiffOn ℝ ∞ D.angularField (physicalDomain h N) := by
  intro w hw
  exact ((fun {w : SpaceTime} hw
   (hA : physicalQ h w ≤ ChartScales.Q N) ↦ show ContDiffAt ℝ ∞ D.angularField w by
      by_cases hts : w ∈ tsupport D.field
      · obtain ⟨n, hn, hqn, hnq, hu, _⟩ := exists_field_germ D hh hh1 hU hcover hw hA
        exact (field_smoothAt D hh hh1 ha hab hU hcover hsm hs hw hA).smul
          ((angularVector_smooth.contDiffAt (isOpen_ne.mem_nhds (PhysicalGraphBounds.scaledRadial_ne_zero
              (PhysicalGraphBounds.annulus_axisFree (div_pos ha (by norm_num : (0 : ℝ) < 4)) (D.annulus_on_tsupport hh hh1 ha hab hU hs n hn hw hu (show physicalQ h w / 2 ≤ ChartScales.Q n by
                  have := physicalQ_pos hh hh1 hw
                  linarith) hnq.le hts))))).comp w
            PhysicalGraphBounds.radialProjection.contDiff.contDiffAt)
      · exact contDiffAt_const.congr_of_eventuallyEq (D.angularField_zero_germ hts)) hw.1 hw.2.le).contDiffWithinAt

/-! ## Native class inputs on the same region -/

/-! ## Open physical sublevel interfaces -/

theorem field_sublevel_smooth (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {qbig} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ D.field (CutStageEstimates.physicalSublevel h qbig) :=
  (field_smooth D hh hh1 ha hab hU hcover hsm hs).mono
    (fun _ hw => ⟨hw.1, hw.2.trans_le hq⟩)

theorem angularField_sublevel_smooth (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {qbig} (hq : qbig ≤ ChartScales.Q N) :
    ContDiffOn ℝ ∞ D.angularField (CutStageEstimates.physicalSublevel h qbig) :=
  (angularField_smooth D hh hh1 ha hab hU hcover hsm hs).mono
    (fun _ hw => ⟨hw.1, hw.2.trans_le hq⟩)

theorem field_sublevel_bound (D : CoherentFamily h degree N Δ U E)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain} (hj : NativeJets N U gain D.native)
    {qbig} (hq : qbig ≤ ChartScales.Q N) m :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m D.field w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨C, hC, hb⟩ := field_jet_bound D hh hh1 ha hab hN hU hcover hsm hs hj m
  exact ⟨C, hC, fun w hw hqw => hb w hw.1
    (PhysicalStageBounds.abs_time_le_one hh hh1 hw.1 hqw) (hw.2.le.trans hq)⟩

theorem angularField_sublevel_bound (D : CoherentFamily h degree N Δ U ℝ)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a < b) (hN : 4 ≤ N)
    (hU : IsOpen U)
    (hcover : PhysicalMeanDomain.normalizedSlowDomain (2 * h) (1 / 2) 2 ⊆ U)
    (hsm : ∀ n ≥ N, ContDiffOn ℝ ∞ (D.native n) (PhysicalMeanDomain.slowDomain U))
    (hs : NativeSupport h a b N U D.native) {gain} (hj : NativeJets N U gain D.native)
    {qbig} (hq : qbig ≤ ChartScales.Q N) m :
    ∃ C, 0 ≤ C ∧ ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m D.angularField w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
  obtain ⟨C, hC, hb⟩ : ∃ C, 0 ≤ C ∧ ∀ w, w ∈ preterminal → |w.1| ≤ 1 →
      physicalQ h w ≤ ChartScales.Q N →
      ‖iteratedFDeriv ℝ m D.angularField w‖ ≤ C * physicalQ h w ^ (gain - loss degree m) := by
    obtain ⟨A, hA, e, hD⟩ := hj m
    obtain ⟨C, hC, hb⟩ := bandAngularField_jet_bound (b := 2 * b)
      hh.le hh1.le (div_pos ha (by norm_num : (0 : ℝ) < 4)) Δ m gain degree e A hA
    refine ⟨C, hC, ?_⟩
    intro w hw ht hB
    have hq := physicalQ_pos hh hh1 hw
    by_cases hts : w ∈ tsupport D.field
    · obtain ⟨n, hn, hqn, hnq, hu, he⟩ := (fun D
        hh hh1 hU
        hcover
        {w : SpaceTime} (hw : w ∈ preterminal) (hB : physicalQ h w ≤ ChartScales.Q N) ↦ show ∃ n, N ≤ n ∧ physicalQ h w ≤ ChartScales.Q n ∧
          ChartScales.Q n < 2 * physicalQ h w ∧
          (graph h n (D.gap n) w).2.1 ∈ U ∧
          D.angularField =ᶠ[𝓝 w] bandAngularField h n (D.gap n) degree (D.native n) by
        obtain ⟨n, hn, hqn, hnq, hu, _⟩ := exists_field_germ D hh hh1 hU hcover hw hB
        exact ⟨n, hn, hqn, hnq, hu, D.angularField_germ hU n hn hw hu⟩) D hh hh1 hU hcover hw hB
      have hlo : physicalQ h w / 2 ≤ ChartScales.Q n := by linarith
      rw [iteratedFDeriv_eq_of_eventuallyEq he m]
      apply hb n (hN.trans hn) (D.gap n) (D.gap_le n hn) w (D.annulus_on_tsupport hh hh1 ha hab hU hs n hn hw hu hlo hnq.le hts) ht
        (physicalQ h w) hq hlo hnq.le (D.native n)
      · exact SmoothNear.of_open (PhysicalMeanDomain.slowDomain_open hU) (hsm n hn) hu
      · intro j hjm
        simpa [Real.rpow_natCast] using hD n hn _ hu j hjm
    · rw [jet_zero_off_tsupport _ _
        (notMem_tsupport_iff_eventuallyEq.2 (D.angularField_zero_germ hts)), norm_zero]
      positivity
  exact ⟨C, hC, fun w hw hqw => hb w hw.1
    (PhysicalStageBounds.abs_time_le_one hh hh1 hw.1 hqw) (hw.2.le.trans hq)⟩

end NavierStokes.LocalMeanPhysicalBounds
