module

public import NavierStokes.PhysicalCopyBounds
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.TacticsExtra
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Real

@[expose] public section

/-!
# Physical copy bounds from local native smoothness

Raw native coefficients and phase profiles are only used on their valid open
patches.  A smooth bump produces a globally smooth function with the exact same
germ at one evaluation point.  The physical carrier bound measures only jets at
that point, so no bound on the extension away from it is needed.
-/

noncomputable section

namespace NavierStokes.LocalPhysicalCopyBounds

open Set Function Filter ProblemStatement PhysicalWaveSum PhysicalCopyBounds
open scoped Topology ContDiff BigOperators

section SmoothExtensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness on one genuine open neighborhood.  Unlike a bare
`ContDiffAt ℝ ∞`, the same neighborhood works for all derivative orders. -/
def SmoothNear (f : E → F) (x : E) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U

theorem SmoothNear.of_open {f : E → F} {U} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x} (hx : x ∈ U) : SmoothNear f x :=
  ⟨U, hU, hx, hf⟩

theorem SmoothNear.contDiffAt {f : E → F} {x} (hf : SmoothNear f x) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hx, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds hx)

/-- Construct the replacement using a smooth bump inside the actual open
patch.  Its values and all its derivatives agree with the raw input near `x`.
No bound on the extension away from `x` is imposed or used. -/
theorem SmoothNear.exists_global_germ [FiniteDimensional ℝ E]
    {f} {x} (hf : SmoothNear f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨U, hU, hx, hA⟩ := hf
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hbs : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact hB
  refine ⟨fun y => b y • f y, ?_, ?_⟩
  · apply (fun {f : E → F} {U : Set E} (hU : IsOpen U)
      (hf : ContDiffOn ℝ ∞ f U)
      (hz : ∀ x, x ∉ U → f =ᶠ[𝓝 x] fun _ => 0) ↦ show ContDiff ℝ ∞ f by
      apply contDiff_iff_contDiffAt.2
      intro x
      by_cases hx : x ∈ U
      · exact hf.contDiffAt (hU.mem_nhds hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx)) hU (b.contDiff.contDiffOn.smul hA)
    intro y hy
    have hz : (b : E → ℝ) =ᶠ[𝓝 y] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 (fun hys => hy (hbs hys))
    filter_upwards [hz] with z hz
    change b z • f z = 0
    change b z = 0 at hz
    rw [hz, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    simp [hy, one_smul]

/-- An interior native jet bound persists at a boundary point where the
actual coefficient is locally smooth.  This covers the zero-extended moving
edges without requiring their points to belong to the open weighted strip. -/
theorem jet_bound_at_closure {f : E → F} {U} {x} {B}
    (hf : ContDiffAt ℝ ∞ f x) (hx : x ∈ closure U) j
    (hb : ∀ y ∈ U, ‖iteratedFDeriv ℝ j f y‖ ≤ B) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  have : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  apply le_of_tendsto (((hf.iteratedFDeriv_right (m := 0) (by simp)).continuousAt : ContinuousAt (iteratedFDeriv ℝ j f) x).norm.mono_left inf_le_left : Tendsto (‖iteratedFDeriv ℝ j f ·‖) (𝓝[U] x)
      (𝓝 ‖iteratedFDeriv ℝ j f x‖))
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hb y hy

end SmoothExtensions

noncomputable def replaceProfiles (c : CarrierData)
    (F G : PhysicalGraphBounds.Slow → ℝ) : CarrierData := { c with F := F, G := G }

noncomputable def slotSlow (c : CarrierData) (a h : ℝ) (n : ℕ) (r0 : ℝ)
    (w : SpaceTime) : PhysicalGraphBounds.Slow :=
  (PhysicalGraphBounds.slotMap (PolarCharts.chart a c.chart)
    (ChartScales.timeCoefficient h n) c.center r0 (PhysicalGraphBounds.physicalLift h n w)).1

theorem slotSlow_continuousAt {a} (ha : 0 < a) c
    h n r0 {w}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) :
    ContinuousAt (slotSlow c a h n r0) w := (((PhysicalGraphBounds.slotMap_smooth (PolarCharts.chart_contDiff ha c.chart)
    (ChartScales.timeCoefficient h n) c.center r0).contDiffAt.comp w ((PhysicalGraphBounds.physicalChart_smooth h n).contDiffAt.prodMk
        (PhysicalGraphBounds.contDiffAt_nativeGraph h n hw))).fst).continuousAt

/-- Replacing native inputs by functions with the same germs preserves the
actual physical carrier germ, including the full phase. -/
theorem commonWave_germ {a} (ha : 0 < a) h n d r0
    c j {amp amp'}
    {F G} {w}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0)
    (hamp : amp =ᶠ[𝓝 (commonLift h n d w)] amp')
    (hF : c.F =ᶠ[𝓝 (slotSlow c a h n r0 w)] F)
    (hG : c.G =ᶠ[𝓝 (slotSlow c a h n r0 w)] G) :
    commonWave a h n d r0 c amp j =ᶠ[𝓝 w]
      commonWave a h n d r0 (replaceProfiles c F G) amp' j := by
  have ha' := hamp.comp_tendsto (commonLift_smoothAt h n d hw).continuousAt
  have hF' := hF.comp_tendsto (slotSlow_continuousAt ha c h n r0 hw)
  have hG' := hG.comp_tendsto (slotSlow_continuousAt ha c h n r0 hw)
  filter_upwards [ha', hF', hG'] with y hya hyF hyG
  dsimp [comp_apply] at hya hyF hyG
  simp [slotSlow] at hyF hyG
  simp [commonWave, replaceProfiles, CarrierData.phase, PhysicalGraphBounds.liftedPhase,
    comp_apply, PhaseCalculus.phase, hya, hyF, hyG]

/-- The pointwise global-carrier estimate applies to the constructed
same-germ replacements.  Its constants therefore remain unchanged. -/
theorem common_carrier_physical_bound_local {h a b Z r0 P B eBase : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (ha : 0 < a)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (heBase : 0 ≤ eBase)
    Δ m (g eAmp A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C, 0 ≤ C ∧ ∀ n, 4 ≤ n → ∀ d, d ≤ Δ →
      ∀ w, PhysicalGraphBounds.scaledRadial n w ∈ PhysicalGraphBounds.annulus a b →
      |w.1| ≤ 1 → ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h n w)‖ ≤ Z →
      ∀ q, 0 < q → q / 2 ≤ ChartScales.Q n → ChartScales.Q n ≤ 2 * q →
      ∀ (c : CarrierData) (amp : LiftPoint → ℂ) (j : ℤ),
      |c.angular| ≤ P → |c.axial| ≤ P → |c.radial| ≤ P →
      |PhysicalGraphBounds.etaCoordinate (PhysicalGraphBounds.nativeGraph h n w - c.center)| ≤ r0 →
      SmoothNear amp (commonLift h n d w) → SmoothNear c.F (slotSlow c a h n r0 w) →
      SmoothNear c.G (slotSlow c a h n r0 w) → |(j : ℝ)| ≤ H →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i amp (commonLift h n d w)‖ ≤
        A * ChartScales.Q n ^ g * ChartScales.S n ^ eAmp) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i c.F (slotSlow c a h n r0 w)‖ ≤
        B * ChartScales.S n ^ eBase) →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i c.G (slotSlow c a h n r0 w)‖ ≤
        B * ChartScales.S n ^ eBase) →
      ‖iteratedFDeriv ℝ m (commonWave a h n d r0 c amp j) w‖ ≤
        C * q ^ (g - PhysicalGraphBounds.waveLoss h m) := by
  obtain ⟨C, hC, hb⟩ := common_carrier_physical_bound (b := b)
    hh hh1 ha hZ hr0 hP hB heBase Δ m g eAmp A H hA hH
  refine ⟨C, hC, ?_⟩
  intro n hn d hd w hG ht hz q hq hlo hhi c amp j hp hpz hpx hJ hF hD hE hj hab hFb hGb
  obtain ⟨amp', ha', hea⟩ := hF.exists_global_germ
  obtain ⟨F, hF', heF⟩ := hD.exists_global_germ
  obtain ⟨G, hG', heG⟩ := hE.exists_global_germ
  have hI := PhysicalGraphBounds.scaledRadial_ne_zero (PhysicalGraphBounds.annulus_axisFree ha hG)
  rw [iteratedFDeriv_eq_of_eventuallyEq (commonWave_germ ha h n d r0 c j hI hea heF heG) m]
  apply hb n hn d hd w hG ht hz q hq hlo hhi (replaceProfiles c F G) amp' j
    hp hpz hpx hJ ha' hF' hG' hj
  · intro i hi
    rw [← iteratedFDeriv_eq_of_eventuallyEq hea i]
    exact hab i hi
  · intro i hi
    change ‖iteratedFDeriv ℝ i F (slotSlow c a h n r0 w)‖ ≤ _
    rw [← iteratedFDeriv_eq_of_eventuallyEq heF i]
    exact hFb i hi
  · intro i hi
    change ‖iteratedFDeriv ℝ i G (slotSlow c a h n r0 w)‖ ≤ _
    rw [← iteratedFDeriv_eq_of_eventuallyEq heG i]
    exact hGb i hi

/-! ## Support-local families -/

/-- Only the primitive support geometry and angular integrality.  There is
no global smoothness condition in this record. -/
structure SupportData {H : ℕ} {K : Type*} (f : CopyFamily H K)
    (a b h r0 Z : ℝ) (Δ : ℕ) : Prop where
  gap_le : ∀ L, f.gap L ≤ Δ
  gap_native : ∀ L, f.gap L ≤ ChartScales.nativeIndex h L.val.1
  angular_integer : ∀ k L, ∃ m : ℤ,
    (ChartScales.carrier h L.val.1 : ℝ) * (f.carrier k L).angular = (m : ℝ)
  geometry_support : ∀ k I y,
    f.amplitude k I (commonLift h I.1.val.1 (f.gap I.1) y) ≠ 0 →
      PhysicalGraphBounds.scaledRadial I.1.val.1 y ∈ PhysicalGraphBounds.annulus a b ∧
      ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h I.1.val.1 y)‖ ≤ Z ∧
      |PhysicalGraphBounds.etaCoordinate
        (PhysicalGraphBounds.nativeGraph h I.1.val.1 y - (f.carrier k I.1).center)| ≤ r0
  mask_support : ∀ k I y, y ∈ preterminal →
    f.amplitude k I (commonLift h I.1.val.1 (f.gap I.1) y) ≠ 0 →
      physicalMask (CoordinateAlgebra.D h) I.1.val (physicalParams h y) ≠ 0

/-- The genuine raw inputs need be smooth only near points at which this
copy has support.  In particular, phase profiles need not be smooth at a
singular totalization of `coordinateQ` outside the actual native patch. -/
structure SmoothData {H : ℕ} {K : Type*} (f : CopyFamily H K) (a h r0 : ℝ) : Prop where
  amplitude : ∀ k I w, w ∈ preterminal → w ∈ tsupport (f.term a h r0 I k) →
    SmoothNear (f.amplitude k I) (commonLift h I.1.val.1 (f.gap I.1) w)
  profiles : ∀ k I w, w ∈ preterminal → w ∈ tsupport (f.term a h r0 I k) →
    ∀ chart,
    PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PolarCharts.chartDomain a chart →
    SmoothNear (f.carrier k I.1).F
      (slotSlow ((f.carrier k I.1).withChart chart) a h I.1.val.1 r0 w) ∧
    SmoothNear (f.carrier k I.1).G
      (slotSlow ((f.carrier k I.1).withChart chart) a h I.1.val.1 r0 w)

/-- Native jets are needed only for a copy with nonzero local support.
This permits zero germs outside the valid native patch. -/
structure JetData {H : ℕ} {K : Type*} (f : CopyFamily H K) (hc : SupportCells f)
    (a b h r0 P A B g eAmp eBase : ℝ) (m : ℕ) : Prop where
  parameters : ∀ k L, |(f.carrier k L).angular| ≤ P ∧
    |(f.carrier k L).axial| ≤ P ∧ |(f.carrier k L).radial| ≤ P
  jets : ∀ k (I : WaveIndex H) (w : SpaceTime), w ∈ preterminal →
    physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val →
    PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PhysicalGraphBounds.annulus a b →
    commonLift h I.1.val.1 (f.gap I.1) w ∈ (hc.cells I.1).carrier I.1.val.1 k →
    w ∈ tsupport (f.term a h r0 I k) →
    (∀ i ≤ m, ‖iteratedFDeriv ℝ i (f.amplitude k I) (commonLift h I.1.val.1 (f.gap I.1) w)‖ ≤
      A * ChartScales.Q I.1.val.1 ^ g * ChartScales.S I.1.val.1 ^ eAmp) ∧
    ∀ chart,
    PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PolarCharts.chartDomain a chart →
    (∀ i ≤ m, ‖iteratedFDeriv ℝ i (f.carrier k I.1).F
      (slotSlow ((f.carrier k I.1).withChart chart) a h I.1.val.1 r0 w)‖ ≤
        B * ChartScales.S I.1.val.1 ^ eBase) ∧
    (∀ i ≤ m, ‖iteratedFDeriv ℝ i (f.carrier k I.1).G
      (slotSlow ((f.carrier k I.1).withChart chart) a h I.1.val.1 r0 w)‖ ≤
        B * ChartScales.S I.1.val.1 ^ eBase)

variable {H Δ : ℕ} {K : Type*} {f : CopyFamily H K} {a b h r0 Z : ℝ}

theorem SupportData.tsupport_geometry (hr : SupportData f a b h r0 Z Δ)
    I k {w} (hw : w ∈ tsupport (f.term a h r0 I k)) :
    PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PhysicalGraphBounds.annulus a b ∧
      ‖PhysicalGraphBounds.liftZT (PhysicalGraphBounds.physicalLift h I.1.val.1 w)‖ ≤ Z ∧
      |PhysicalGraphBounds.etaCoordinate
        (PhysicalGraphBounds.nativeGraph h I.1.val.1 w - (f.carrier k I.1).center)| ≤ r0 :=
  globalWave_tsupport_geometry (f.carrier k I.1) (f.amplitude k I) I.2.val
    (hr.geometry_support k I) hw

theorem SupportData.periodized_zero_off_annulus (hr : SupportData f a b h r0 Z Δ)
    I {w}
    (hw : PhysicalGraphBounds.scaledRadial I.1.val.1 w ∉ PhysicalGraphBounds.annulus a b) :
    f.periodized a h r0 I =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [(PhysicalGraphBounds.scaledRadial I.1.val.1).continuous.continuousAt
    ((PhysicalGraphBounds.isCompact_annulus a b).isClosed.isOpen_compl.mem_nhds hw)] with y hy
  suffices hz : ∀ k, f.term a h r0 I k y = 0 by
    simp [CopyFamily.periodized, hz, tsum_zero]
  intro k
  apply globalWave_eq_zero
  by_contra hn
  exact hy (hr.geometry_support k I y hn).1

theorem SupportData.periodized_germ_cover (hr : SupportData f a b h r0 Z Δ)
    (hc : SupportCells f) (ha : 0 < a) I w :
    (∃ k, commonLift h I.1.val.1 (f.gap I.1) w ∈ (hc.cells I.1).carrier I.1.val.1 k ∧
      f.periodized a h r0 I =ᶠ[𝓝 w] f.term a h r0 I k) ∨
      f.periodized a h r0 I =ᶠ[𝓝 w] fun _ => 0 := by
  by_cases hA : PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PhysicalGraphBounds.annulus a b
  · exact copySum_pullback_germ_cover (hc.cells I.1) I.1.val.1
      (commonLift h I.1.val.1 (f.gap I.1)) (f.term a h r0 I)
      (hc.term_mem I) (commonLift_continuousAt_of_annulus ha _ _ hA)
  · exact Or.inr (hr.periodized_zero_off_annulus I hA)

theorem SupportData.periodized_support (hr : SupportData f a b h r0 Z Δ)
    I w (hw : w ∈ preterminal)
    (hn : f.periodized a h r0 I w ≠ 0) :
    physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val := by
  by_contra hA
  apply hn
  suffices hz : ∀ k, f.term a h r0 I k w = 0 by
    simp [CopyFamily.periodized, hz, tsum_zero]
  intro k
  by_contra hne
  exact hA (physicalMask_support_subset _ _
    (hr.mask_support k I w hw (left_ne_zero_of_mul hne)))

/-- Local native smoothness and the actual support geometry prove physical
smoothness at every preterminal point.  Outside support this uses the genuine
zero germ, not regularity of an unused raw phase. -/
theorem SupportData.term_smoothAt (hr : SupportData f a b h r0 Z Δ)
    (hs : SmoothData f a h r0) (ha : 0 < a) I k
    w (hw : w ∈ preterminal) : ContDiffAt ℝ ∞ (f.term a h r0 I k) w := by
  by_cases ht : w ∈ tsupport (f.term a h r0 I k)
  · have hB := hr.tsupport_geometry I k ht
    let chart := chooseChart a (PhysicalGraphBounds.scaledRadial I.1.val.1 w)
    have hA : PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PolarCharts.chartDomain a chart :=
      chooseChart_valid ha hB.1
    obtain ⟨mode, hC⟩ := hr.angular_integer k I.1
    have hp := hs.profiles k I w hw ht chart hA
    exact ((fun {a : ℝ} ha h (n d : ℕ) r0
        c {amp : LiftPoint → ℂ} j {w : SpaceTime}
        (hw : PhysicalGraphBounds.radialProjection w ≠ 0)
        (hD : SmoothNear amp (commonLift h n d w))
        (hF : SmoothNear c.F (slotSlow c a h n r0 w))
        (hG : SmoothNear c.G (slotSlow c a h n r0 w)) ↦ show ContDiffAt ℝ ∞ (commonWave a h n d r0 c amp j) w by
          obtain ⟨amp', ha', hea⟩ := hD.exists_global_germ
          obtain ⟨F, hF', heF⟩ := hF.exists_global_germ
          obtain ⟨G, hG', heG⟩ := hG.exists_global_germ
          have hs := commonWave_smoothAt ha h n d r0 (replaceProfiles c F G) ha' hF' hG' j hw
          exact hs.congr_of_eventuallyEq (commonWave_germ ha h n d r0 c j hw hea heF heG)) ha h I.1.val.1 (f.gap I.1) r0
        ((f.carrier k I.1).withChart chart) I.2.val (PhysicalGraphBounds.scaledRadial_ne_zero (PhysicalGraphBounds.annulus_axisFree ha hB.1)) (hs.amplitude k I w hw ht) hp.1 hp.2).congr_of_eventuallyEq (globalWave_eventually_common (r0 := r0) ha I.1.val.1 (f.gap I.1)
        (f.carrier k I.1) (f.amplitude k I) I.2.val mode hC
        (fun y hy => (hr.geometry_support k I y hy).1) chart hA)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 ht)

theorem SupportData.periodized_smoothAt (hr : SupportData f a b h r0 Z Δ)
    (hs : SmoothData f a h r0) (hc : SupportCells f) (ha : 0 < a)
    I w (hw : w ∈ preterminal) :
    ContDiffAt ℝ ∞ (f.periodized a h r0 I) w := by
  rcases hr.periodized_germ_cover hc ha I w with ⟨k, _, hg⟩ | hg
  · exact (hr.term_smoothAt hs ha I k w hw).congr_of_eventuallyEq hg
  · exact contDiffAt_const.congr_of_eventuallyEq hg

theorem SupportData.sum_smooth (hr : SupportData f a b h r0 Z Δ)
    (hs : SmoothData f a h r0) (hc : SupportCells f) (ha : 0 < a)
    (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (f.sum a h r0) preterminal :=
  masked_finsum_smooth hh hh1 (f.periodized a h r0)
    (hr.periodized_smoothAt hs hc ha) hr.periodized_support

/-- The same physical derivative loss as before, with only local raw input
smoothness.  The pointwise smooth replacements never enter the output field. -/
theorem physical_sum_jet_bound {h a b Z r0 P B eBase}
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a)
    (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0) (hP : 1 ≤ P) (hB : 1 ≤ B) (heBase : 0 ≤ eBase)
    H Δ m g eAmp A (hA : 0 ≤ A) :
    ∃ C, 0 ≤ C ∧ ∀ f : CopyFamily H K,
      SupportData f a b h r0 Z Δ → SmoothData f a h r0 → ∀ hc,
      JetData f hc a b h r0 P A B g eAmp eBase m →
      ∀ w, w ∈ preterminal → |w.1| ≤ 1 →
      ‖iteratedFDeriv ℝ m (f.sum a h r0) w‖ ≤
        C * physicalQ h w ^ (g - PhysicalGraphBounds.waveLoss h m) := by
  obtain ⟨C, hC, hI⟩ := common_carrier_physical_bound_local (b := b) hh.le hh1.le ha
    hZ hr0 hP hB heBase Δ m g eAmp A (H : ℝ) hA (Nat.cast_nonneg H)
  refine ⟨((2250 * (2 * H + 1) : ℕ) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro f hr hs hc hb w hw ht
  have hq := physicalQ_pos hh hh1 hw
  refine ((masked_finsum_jet_bound hh hh1 (f.periodized a h r0)
      (hr.periodized_smoothAt hs hc ha) hr.periodized_support hw m
      (B := C * physicalQ h w ^ (g - PhysicalGraphBounds.waveLoss h m)) (by positivity)) ?_).trans_eq (by ring)
  intro I hD
  rcases hr.periodized_germ_cover hc ha I w with ⟨k, _, hg⟩ | hg <;> rw [iteratedFDeriv_eq_of_eventuallyEq hg m]
  · exact (show ∀ (I : WaveIndex H),
          physicalParams h w ∈ labelRegion (CoordinateAlgebra.D h) I.1.val → ∀ k,
          ‖iteratedFDeriv ℝ m (f.term a h r0 I k) w‖ ≤
            C * physicalQ h w ^ (g - PhysicalGraphBounds.waveLoss h m) by
            intro I hD k
            by_cases hts : w ∈ tsupport (f.term a h r0 I k)
            · have hF := hr.tsupport_geometry I k hts
              have hJ := hc.term_tsupport_mem ha I k hF.1 hts
              obtain ⟨mode, hK⟩ := hr.angular_integer k I.1
              let chart := chooseChart a (PhysicalGraphBounds.scaledRadial I.1.val.1 w)
              have hE : PhysicalGraphBounds.scaledRadial I.1.val.1 w ∈ PolarCharts.chartDomain a chart :=
                chooseChart_valid ha hF.1
              change ‖iteratedFDeriv ℝ m (globalWave a h I.1.val.1 (f.gap I.1) r0
                (f.carrier k I.1) (f.amplitude k I) I.2.val) w‖ ≤ _
              rw [iteratedFDeriv_eq_of_eventuallyEq (globalWave_eventually_common (r0 := r0) ha I.1.val.1 (f.gap I.1)
                  (f.carrier k I.1) (f.amplitude k I) I.2.val mode hK
                  (fun y hy => (hr.geometry_support k I y hy).1) chart hE) m]
              have hH := labelRegion_active_relation hD
              have hp := hs.profiles k I w hw hts chart hE
              have hG := hb.jets k I w hw hD hF.1 hJ hts
              exact hI I.1.val.1 I.1.property (f.gap I.1) (hr.gap_le I.1)
                w hF.1 ht hF.2.1 (physicalQ h w) hq hH.1 hH.2
                ((f.carrier k I.1).withChart chart) (f.amplitude k I) I.2.val
                (hb.parameters k I.1).1 (hb.parameters k I.1).2.1 (hb.parameters k I.1).2.2 hF.2.2
                (hs.amplitude k I w hw hts) hp.1 hp.2 (harmonic_bound I.2)
                hG.1 (hG.2 chart hE).1 (hG.2 chart hE).2
            · rw [jet_zero_off_tsupport _ _ hts, norm_zero]
              positivity) I hD k
  · simp [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

/-! ## Deriving local smoothness from padded native patches -/

/-- Actual native closed cores inside the open smooth patches.  The core
support fields concern input amplitudes and their native phase evaluation,
not the smoothness or derivatives of a final physical output. -/
structure PatchData (f : CopyFamily H K) (a h r0 : ℝ) where
  amplitudeDomain : K → WaveIndex H → Set LiftPoint
  amplitudeCore : K → WaveIndex H → Set LiftPoint
  amplitudeOpen : ∀ k I, IsOpen (amplitudeDomain k I)
  amplitudeClosed : ∀ k I, IsClosed (amplitudeCore k I)
  amplitudeSubset : ∀ k I, amplitudeCore k I ⊆ amplitudeDomain k I
  amplitudeSmooth : ∀ k I, ContDiffOn ℝ ∞ (f.amplitude k I) (amplitudeDomain k I)
  amplitudeSupport : ∀ k I, support (f.amplitude k I) ⊆ amplitudeCore k I
  slowDomain : K → BandLabel → Set PhysicalGraphBounds.Slow
  slowCore : K → BandLabel → Set PhysicalGraphBounds.Slow
  slowOpen : ∀ k L, IsOpen (slowDomain k L)
  slowClosed : ∀ k L, IsClosed (slowCore k L)
  slowSubset : ∀ k L, slowCore k L ⊆ slowDomain k L
  FSmooth : ∀ k L, ContDiffOn ℝ ∞ (f.carrier k L).F (slowDomain k L)
  GSmooth : ∀ k L, ContDiffOn ℝ ∞ (f.carrier k L).G (slowDomain k L)
  slowSupport : ∀ k I y, y ∈ preterminal →
    f.amplitude k I (commonLift h I.1.val.1 (f.gap I.1) y) ≠ 0 →
    ∀ chart,
    PhysicalGraphBounds.scaledRadial I.1.val.1 y ∈ PolarCharts.chartDomain a chart →
    slotSlow ((f.carrier k I.1).withChart chart) a h I.1.val.1 r0 y ∈ slowCore k I.1

theorem SupportData.sum_locally_finite (hr : SupportData f a b h r0 Z Δ)
    (hh : 0 < h) (hh1 : h < 1 / 2) {w} (hw : w ∈ preterminal) :
    ∃ s, s.card ≤ 2250 * (2 * H + 1) ∧
      f.sum a h r0 =ᶠ[𝓝 w] fun y => ∑ I ∈ s, f.periodized a h r0 I y := by
  obtain ⟨s, hs, he⟩ := masked_finsum_eventually hh hh1 (f.periodized a h r0)
    hr.periodized_support hw
  exact ⟨s, waveRegion_card_le (physicalQ_pos hh hh1 hw) s (fun I hI => (hs I).1 hI), he⟩

/-! ## Weighted bounds confined to the genuine native strip -/

section LocalWeightedInputs

open WeightedClasses LabelSumBounds

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- The lower weighted input is only smooth on its actual open native
strip.  No global smoothness or global support condition on its raw
totalization is included. -/
structure LocalSourceBounds (s : StripData D) (h α : ℝ)
    (w : ι → ℕ → D → ℝ) (source : ι → ℕ → D → E) : Prop where
  uniform : UniformClass s w α source
  flat_geometry : ∃ cL cR L, ∃ ρ, PhysicalClassBounds.FlatGeometry s cL cR L ρ
  weight_le : ∃ c : ℝ, 0 < c ∧ ∀ l n x, x ∈ s.domain → w l n x ≤ s.zeta x ^ c
  epsilon_eq : ∀ n, s.epsilon n = ChartScales.epsilon h n
  slow_le : ∃ C, 1 ≤ C ∧ ∃ p,
    ∀ n, 4 ≤ n → s.slow n ≤ C * ChartScales.S n ^ p

/-- Absorb the actual two flat edges and keep the estimate on the valid
strip.  Extending the raw source outside that strip is unnecessary. -/
theorem LocalSourceBounds.chart_bound {s} {α}
    {w} {source : ι → ℕ → D → E}
    (hs : LocalSourceBounds s h α w source) m :
    ∃ A, 0 ≤ A ∧ ∃ p, ∀ l n, 4 ≤ n → ∀ x ∈ s.domain, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (source l n) x‖ ≤
        A * ChartScales.Q n ^ (h * α) * ChartScales.S n ^ p := by
  obtain ⟨cL, cR, L, ρ, hB⟩ := hs.flat_geometry
  obtain ⟨c, hc, hw⟩ := hs.weight_le
  obtain ⟨C, hC, q, hD⟩ := hs.slow_le
  obtain ⟨A, hA, p, hb⟩ := PhysicalClassBounds.UniformClass.edge_absorbed
    hB hc hs.uniform hw m
  refine ⟨A * C ^ p, mul_nonneg hA (pow_nonneg (zero_le_one.trans hC) _), q * p, ?_⟩
  intro l n hn x hx j hj
  calc
    _ ≤ A * s.epsilon n ^ α * s.slow n ^ p := hb l n x hx j hj
    _ ≤ A * s.epsilon n ^ α * (C * ChartScales.S n ^ q) ^ p :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (hD n hn) p)
        (mul_nonneg hA (rpow_pos_of_pos (s.epsilon_pos n) α).le)
    _ = _ := by rw [(show s.epsilon n ^ α = ChartScales.Q n ^ (h * α) by rw [hs.epsilon_eq, ChartScales.epsilon, ← rpow_mul (ChartScales.Q_pos n).le]), mul_pow, ← pow_mul]; ring

/-- Higher chain-rule estimate using only open source and target patches. -/
theorem composition_jet_bound_on {X} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : D → E} {φ} {U} {V}
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hmap : MapsTo φ U V)
    {x : X} (hx : x ∈ U) m {A B} (hA : 0 ≤ A) (hB : 1 ≤ B)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (φ x)‖ ≤ A)
    (hφb : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i φ x‖ ≤ B) :
    ∀ j ≤ m, ‖iteratedFDeriv ℝ j (g ∘ φ) x‖ ≤ (m.factorial : ℝ) * A * B ^ m := by
  intro j hj
  have hb := norm_iteratedFDerivWithin_comp_le hg hφ (nat_le_infty j)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hx (C := A) (D := B)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hV (hmap hx)]
      exact hgb i (hi.trans hj))
    (fun i hi hij => by
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      exact (hφb i hi (hij.trans hj)).trans (by simpa using pow_le_pow_right₀ hB hi))
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hb
  exact hb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity))

/-- The genuine common-chart formula holds on the open interior.  Supported
physical points may lie in its closure, including a moving radial edge. -/
structure CommonChart (f : CopyFamily H K) (hc : SupportCells f)
    (a b h r0 σ : ℝ) (source : ι → ℕ → D → ℂ) where
  sourceIndex : K → WaveIndex H → ι
  map : K → WaveIndex H → LiftPoint → D
  domain : K → WaveIndex H → Set LiftPoint
  open_domain : ∀ k I, IsOpen (domain k I)
  smooth : ∀ k I, ContDiffOn ℝ ∞ (map k I) (domain k I)
  positive_jets : ∀ m, ∃ B, 1 ≤ B ∧ ∃ q,
    ∀ k I x, x ∈ domain k I → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j (map k I) x‖ ≤ B * ChartScales.S I.1.val.1 ^ q
  amplitude_eq : ∀ k I, EqOn (f.amplitude k I)
    (fun x => (ChartScales.Q I.1.val.1 ^ σ) • source (sourceIndex k I) I.1.val.1 (map k I x))
    (domain k I)
  contains : ∀ k I z, z ∈ preterminal →
    physicalParams h z ∈ labelRegion (CoordinateAlgebra.D h) I.1.val →
    PhysicalGraphBounds.scaledRadial I.1.val.1 z ∈ PhysicalGraphBounds.annulus a b →
    commonLift h I.1.val.1 (f.gap I.1) z ∈ (hc.cells I.1).carrier I.1.val.1 k →
    z ∈ tsupport (f.term a h r0 I k) →
    commonLift h I.1.val.1 (f.gap I.1) z ∈ closure (domain k I)

theorem commonChart_amplitude_bound {s} {α σ}
    {w} {source : ι → ℕ → D → ℂ}
    (hs : LocalSourceBounds s h α w source) {hc}
    (hchart : CommonChart f hc a b h r0 σ source)
    (hmap : ∀ k I, MapsTo (hchart.map k I) (hchart.domain k I) s.domain) m :
    ∃ A, 0 ≤ A ∧ ∃ p, ∀ k I x, x ∈ hchart.domain k I → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (f.amplitude k I) x‖ ≤
        A * ChartScales.Q I.1.val.1 ^ (h * α + σ) * ChartScales.S I.1.val.1 ^ p := by
  obtain ⟨A, hA, p, hb⟩ := hs.chart_bound m
  obtain ⟨B, hB, q, hq⟩ := hchart.positive_jets m
  refine ⟨(m.factorial : ℝ) * A * B ^ m, by positivity, p + q * m, ?_⟩
  intro k I x hx j hj
  have hS : 1 ≤ ChartScales.S I.1.val.1 := PhysicalGraphBounds.S_ge_one (by have := I.1.property; omega)
  have hQ := ChartScales.Q_pos I.1.val.1
  have hS0 : 0 ≤ ChartScales.S I.1.val.1 := zero_le_one.trans hS
  rw [iteratedFDeriv_eq_of_eventuallyEq (eventuallyEq_of_mem ((hchart.open_domain k I).mem_nhds hx) (hchart.amplitude_eq k I) : f.amplitude k I =ᶠ[𝓝 x] fun y => (ChartScales.Q I.1.val.1 ^ σ) •
      source (hchart.sourceIndex k I) I.1.val.1 (hchart.map k I y)) j]
  change ‖iteratedFDeriv ℝ j (fun x => (ChartScales.Q I.1.val.1 ^ σ) •
    (source (hchart.sourceIndex k I) I.1.val.1 ∘ hchart.map k I) x) x‖ ≤ _
  simp only [iteratedFDeriv_const_smul_apply' ((((hs.uniform.smooth (hchart.sourceIndex k I) I.1.val.1).contDiffAt (s.isOpen_domain.mem_nhds (hmap k I hx))).comp x ((hchart.smooth k I).contDiffAt ((hchart.open_domain k I).mem_nhds hx)) : ContDiffAt ℝ ∞ (source (hchart.sourceIndex k I) I.1.val.1 ∘ hchart.map k I) x).of_le (nat_le_infty j)), norm_smul (ChartScales.Q I.1.val.1 ^ σ) (iteratedFDeriv ℝ j (source (hchart.sourceIndex k I) I.1.val.1 ∘ hchart.map k I) x), norm_of_nonneg (rpow_pos_of_pos hQ σ).le]
  calc
    _ ≤ ChartScales.Q I.1.val.1 ^ σ * ((m.factorial : ℝ) *
        (A * ChartScales.Q I.1.val.1 ^ (h * α) * ChartScales.S I.1.val.1 ^ p) *
        (B * ChartScales.S I.1.val.1 ^ q) ^ m) :=
      mul_le_mul_of_nonneg_left (composition_jet_bound_on (hchart.open_domain k I) s.isOpen_domain
          (hs.uniform.smooth (hchart.sourceIndex k I) I.1.val.1)
          (hchart.smooth k I) (hmap k I) hx m (show 0 ≤ A * ChartScales.Q I.1.val.1 ^ (h * α) * ChartScales.S I.1.val.1 ^ p by positivity) (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hS) : 1 ≤ B * ChartScales.S I.1.val.1 ^ q)
          (fun j hj => hb (hchart.sourceIndex k I) I.1.val.1 I.1.property
            (hchart.map k I x) (hmap k I hx) j hj)
          (fun j hj hjm => hq k I x hx j hj hjm) j hj) (rpow_pos_of_pos hQ σ).le
    _ = _ := by rw [rpow_add hQ, pow_add, mul_pow, ← pow_mul]; ring

theorem localStrippedClass_of_weighted {s} {α σ P}
    {w} {source : ι → ℕ → D → ℂ}
    (hs : LocalSourceBounds s h α w source) {hc}
    (hchart : CommonChart f hc a b h r0 σ source)
    (hmap : ∀ k I, MapsTo (hchart.map k I) (hchart.domain k I) s.domain)
    (hb : CarrierBounds f hc a b h r0)
    (hsmooth : SmoothData f a h r0)
    (hp : ∀ k L, |(f.carrier k L).angular| ≤ P ∧
      |(f.carrier k L).axial| ≤ P ∧ |(f.carrier k L).radial| ≤ P) m :
    ∃ A, 0 ≤ A ∧ ∃ B, 1 ≤ B ∧ ∃ p q : ℕ,
      JetData f hc a b h r0 P A B (h * α + σ) p q m := by
  obtain ⟨A, hA, p, hAp⟩ := commonChart_amplitude_bound hs hchart hmap m
  obtain ⟨B, hB, q, hBq⟩ := hb.profile_bound m
  refine ⟨A, hA, B, hB, p, q, hp, ?_⟩
  intro k I z hz hC hF hD hts
  constructor
  · intro j hj
    simpa [rpow_natCast] using jet_bound_at_closure
      (hsmooth.amplitude k I z hz hts).contDiffAt
      (hchart.contains k I z hz hC hF hD hts) j
      (fun y hy => hAp k I y hy j hj)
  · intro chart hE
    constructor <;> intro j hj
    · have he := (hBq k I.1 _ (hb.contains k I z hz hC hF hD chart hE) j hj).1
      simp [rpow_natCast]
      exact he
    · have he := (hBq k I.1 _ (hb.contains k I z hz hC hF hD chart hE) j hj).2
      simp [rpow_natCast]
      exact he

theorem physical_sum_jet_bound_of_weighted {s} {α σ P}
    {w} {source : ι → ℕ → D → ℂ}
    (hsource : LocalSourceBounds s h α w source) {hc}
    (hchart : CommonChart f hc a b h r0 σ source)
    (hmap : ∀ k I, MapsTo (hchart.map k I) (hchart.domain k I) s.domain)
    (hb : CarrierBounds f hc a b h r0)
    (hr : SupportData f a b h r0 Z Δ) (hs : SmoothData f a h r0)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0)
    (hP : 1 ≤ P) (hp : ∀ k L, |(f.carrier k L).angular| ≤ P ∧
      |(f.carrier k L).axial| ≤ P ∧ |(f.carrier k L).radial| ≤ P) m :
    ∃ C, 0 ≤ C ∧ ∀ z,
      z ∈ preterminal → |z.1| ≤ 1 →
      ‖iteratedFDeriv ℝ m (f.sum a h r0) z‖ ≤
        C * physicalQ h z ^ (h * α - PhysicalClassBounds.physicalLoss h σ m) := by
  obtain ⟨A, hA, B, hB, p, q, hE⟩ := localStrippedClass_of_weighted hsource hchart hmap hb hs hp m
  obtain ⟨C, hC, hD⟩ := physical_sum_jet_bound (K := K)
    (b := b) hh hh1 ha hZ hr0 hP hB (Nat.cast_nonneg q) H Δ m
      (h * α + σ) p A hA
  refine ⟨C, hC, ?_⟩
  intro z hz ht
  convert! hD f hr hs hc hE z hz ht using 1
  congr 2
  unfold PhysicalClassBounds.physicalLoss
  ring

end LocalWeightedInputs

/-! ## Real Cartesian vectors -/

theorem vectorSum_smooth {f : Fin 3 → CopyFamily H K}
    (hr : ∀ i, SupportData (f i) a b h r0 Z Δ)
    (hs : ∀ i, SmoothData (f i) a h r0)
    (hc : ∀ i, SupportCells (f i)) (ha : 0 < a) (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (vectorSum f a h r0) preterminal := by
  apply ContDiffOn.sum
  intro i _
  exact (realCoordinate i).contDiff.comp_contDiffOn ((hr i).sum_smooth (hs i) (hc i) ha hh hh1)

section WeightedVector

open WeightedClasses

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type*}

theorem physical_vector_sum_jet_bound_of_weighted {s} {α σ P}
    {w} {source : ι → ℕ → D → ℂ}
    (hsource : LocalSourceBounds s h α w source) {f : Fin 3 → CopyFamily H K}
    (hc : ∀ i, SupportCells (f i))
    (hchart : ∀ i, CommonChart (f i) (hc i) a b h r0 σ source)
    (hmap : ∀ i k I, MapsTo ((hchart i).map k I) ((hchart i).domain k I) s.domain)
    (hb : ∀ i, CarrierBounds (f i) (hc i) a b h r0)
    (hr : ∀ i, SupportData (f i) a b h r0 Z Δ)
    (hs : ∀ i, SmoothData (f i) a h r0)
    (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hZ : 0 ≤ Z) (hr0 : 0 ≤ r0)
    (hP : 1 ≤ P) (hp : ∀ i k L, |((f i).carrier k L).angular| ≤ P ∧
      |((f i).carrier k L).axial| ≤ P ∧ |((f i).carrier k L).radial| ≤ P) m :
    ∃ C, 0 ≤ C ∧ ∀ z,
      z ∈ preterminal → |z.1| ≤ 1 →
      ‖iteratedFDeriv ℝ m (vectorSum f a h r0) z‖ ≤
        C * physicalQ h z ^ (h * α - PhysicalClassBounds.physicalLoss h σ m) := by
  choose C hC hB using (fun i => physical_sum_jet_bound_of_weighted hsource (hchart i) (hmap i)
      (hb i) (hr i) (hs i) hh hh1 ha hZ hr0 hP (hp i) m)
  refine ⟨3 * ∑ i, C i,
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => hC i)), ?_⟩
  intro z hz ht
  have hq := physicalQ_pos hh hh1 hz
  have hi (i : Fin 3) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  exact ((fun {f : Fin 3 → CopyFamily H K}
        (hr : ∀ i, SupportData (f i) a b h r0 Z Δ)
        (hs : ∀ i, SmoothData (f i) a h r0)
        (hc : ∀ i, SupportCells (f i)) ha hh hh1
        {w : SpaceTime} (hw : w ∈ preterminal) m {B : ℝ}
        (hb : ∀ i, ‖iteratedFDeriv ℝ m ((f i).sum a h r0) w‖ ≤ B) ↦ show ‖iteratedFDeriv ℝ m (vectorSum f a h r0) w‖ ≤ 3 * B by
        have hA i : ContDiffAt ℝ m ((f i).sum a h r0) w :=
          (((hr i).sum_smooth (hs i) (hc i) ha hh hh1).contDiffAt
            (preterminal_open.mem_nhds hw)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
        unfold vectorSum
        rw [iteratedFDeriv_finset_sum_at (f := fun i y => realCoordinate i ((f i).sum a h r0 y)) Finset.univ
          (fun i _ => (realCoordinate i).contDiff.contDiffAt.comp w (hA i))]
        calc
          _ ≤ ∑ i, ‖iteratedFDeriv ℝ m (fun y => realCoordinate i ((f i).sum a h r0 y)) w‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _i, B := by
            apply Finset.sum_le_sum
            intro i _
            exact (norm_jet_linear_comp_at (hA i) (realCoordinate i)).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (norm_realCoordinate_le i)).trans (hb i))
          _ = 3 * B := by simp) hr hs hc ha hh hh1 hz m
      (B := (∑ i, C i) * physicalQ h z ^ (h * α - PhysicalClassBounds.physicalLoss h σ m))
      (fun i => (hB i z hz ht).trans
        (mul_le_mul_of_nonneg_right (hi i) (rpow_pos_of_pos hq _).le))).trans_eq (by ring)

end WeightedVector

end NavierStokes.LocalPhysicalCopyBounds
