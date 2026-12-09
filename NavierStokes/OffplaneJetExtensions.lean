module

public import NavierStokes.GenericEndpointExtension
public import NavierStokes.ActualPhysicalStageBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.CutStageEstimates
public import NavierStokes.MixedDiagonalExtensions
open Real

@[expose] public section

/-!
# Off-plane endpoint extensions from actual raw jets

A compact spacetime localization converts bounds on every actual derivative
in a past half-ball into a genuine smooth extension.  The physical scale is
then localized away from zero, so raw power-logarithmic jet bounds supply
the required estimates without a recursive continuation assumption.
-/

noncomputable section

namespace NavierStokes.OffplaneJetExtensions

open Set Function Filter Metric ProblemStatement
open scoped Topology ContDiff BigOperators

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

noncomputable def pastBall (x : Space) (r : ℝ) : Set SpaceTime :=
  ball (1, x) r ∩ SpacetimeEndpoint.openPast 1

theorem pastBall_open x r : IsOpen (pastBall x r) :=
  isOpen_ball.inter (SpacetimeEndpoint.openPast_isOpen 1)

noncomputable def localBump (x : Space) {r : ℝ} (hr : 0 < r) : ContDiffBump ((1 : ℝ), x) where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem localBump_support x {r} (hr : 0 < r) :
    tsupport (localBump x hr) ⊆ ball ((1 : ℝ), x) r := by
  rw [(localBump x hr).tsupport_eq]
  exact closedBall_subset_ball (by change r / 2 < r; linarith)

section LocalExtension

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def localized (f : SpaceTime → V) (x : Space) {r : ℝ} (hr : 0 < r)
    (w : SpaceTime) : V := localBump x hr w • f w

theorem localized_zero_germ (f : SpaceTime → V) x {r} (hr : 0 < r)
    {w : SpaceTime} (hw : w ∉ tsupport (localBump x hr)) :
    localized f x hr =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with z hz
  simp [localized, hz, Pi.zero_apply, zero_smul]

theorem localized_jets_bounded {f : SpaceTime → V} {x} {r} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (pastBall x r))
    (hb : ∀ m, ∃ C, ∀ w ∈ pastBall x r, ‖iteratedFDeriv ℝ m f w‖ ≤ C) :
    ∀ m, ∃ C, ∀ w ∈ GenericEndpointExtension.openStrip,
      ‖iteratedFDeriv ℝ m (localized f x hr) w‖ ≤ C := by
  choose A hA using hb
  choose C hC hCb using (fun x {r : ℝ} (hr : 0 < r) m ↦ show ∃ C, 0 ≤ C ∧ ∀ w, ‖iteratedFDeriv ℝ m (localBump x hr) w‖ ≤ C by
      obtain ⟨C, hC⟩ := ((localBump x hr).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
        ((localBump x hr).contDiff.continuous_iteratedFDeriv (nat_le_infty m))
      exact ⟨max C 0, le_max_right _ _, fun w => (hC w).trans (le_max_left _ _)⟩) x hr
  intro m
  let K : ℝ := ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * C i * max (A (m - i)) 0
  have hK : 0 ≤ K := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC i)) (le_max_right _ _)
  refine ⟨K, fun w hw => ?_⟩
  by_cases hs : w ∈ tsupport (localBump x hr)
  · have hB : w ∈ pastBall x r :=
      ⟨localBump_support x hr hs, hw.1.2, mem_univ _⟩
    have hD := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ)
      (localBump x hr).contDiff.contDiffOn hf (pastBall_open x r).uniqueDiffOn
      hB (nat_le_infty m)
    simp [iteratedFDerivWithin_of_isOpen _ (pastBall_open x r) hB] at hD
    apply hD.trans
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hCb i w) (Nat.cast_nonneg _))
      ((hA (m - i) w hB).trans (le_max_left _ _))
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC i))
  · have hz : iteratedFDeriv ℝ m (localized f x hr) w = 0 := by
      simpa [iteratedFDeriv_fun_zero, Pi.zero_apply] using
        (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq (localized_zero_germ f x hr hs) m).self_of_nhds
    rw [hz, norm_zero]
    exact hK

variable [CompleteSpace V]

end LocalExtension

section PhysicalScale

/-- One neighborhood controls the physical scale for all derivative
orders. Only the actual past coordinate is used in the conclusion. -/
theorem exists_scale_neighborhood {h qbig} (hh : 0 < h) (hh1 : h < 1 / 2)
    {x} (hx : x 2 ≠ 0)
    (hq : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig) :
    ∃ r, 0 < r ∧ ∀ w ∈ pastBall x r,
      w ∈ CutStageEstimates.physicalSublevel h qbig ∧
      EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2 < PhysicalWaveSum.physicalQ h w ∧
      |w.1| ≤ 1 := by
  have hp := EndpointCoordinates.endpointRoot_pos (2 * h) hx
  have hF := MixedDiagonalExtensions.physicalQ_tendsto_endpoint hh hh1 hx
  have he : ∀ᶠ w in 𝓝[SpacetimeEndpoint.openPast 1] (1, x),
      PhysicalWaveSum.physicalQ h w ∈
        Ioo (EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2) qbig :=
    hF.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, hq⟩)
  obtain ⟨U, hU, hxU, hG⟩ := mem_nhdsWithin.1 he
  obtain ⟨r, hr, hC⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
  refine ⟨min r 1, lt_min hr zero_lt_one, ?_⟩
  intro w hw
  have hwU : w ∈ U := hC (ball_subset_ball (min_le_left _ _) hw.1)
  have hA := hG ⟨hwU, hw.2⟩
  have hE : dist w.1 (1 : ℝ) ≤ dist w ((1 : ℝ), x) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hB : dist w.1 (1 : ℝ) < 1 :=
    hE.trans_lt (hw.1.trans_le (min_le_right _ _))
  have hD : 0 < w.1 := by
    rw [dist_eq] at hB
    have hs := (abs_lt.1 hB).1
    linarith
  exact ⟨⟨hw.2.1, hA.2⟩, hA.1,
    by rw [abs_of_pos hD]; exact hw.2.1.le⟩

end PhysicalScale

section PhysicalExtensions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- A single-field endpoint theorem, including the bounded finite pieces
at stage zero. It assumes only their actual interior jet estimates. -/
theorem extension_of_powerLog_jets {h qbig} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : qbig ≤ 1) {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (CutStageEstimates.physicalSublevel h qbig))
    (hb : ∀ m, ∃ C p e : ℝ, ∀ w ∈ CutStageEstimates.physicalSublevel h qbig,
      |w.1| ≤ 1 → PhysicalWaveSum.physicalQ h w ≤ 1 →
      ‖iteratedFDeriv ℝ m f w‖ ≤
        C * (1 + |log (PhysicalWaveSum.physicalQ h w)|) ^ p *
          PhysicalWaveSum.physicalQ h w ^ e)
    {x : Space} (hx : x 2 ≠ 0)
    (hqx : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) := by
  obtain ⟨r, hr, hA⟩ := exists_scale_neighborhood hh hh1 hx hqx
  apply (fun {f : SpaceTime → V} {x : Space} {r : ℝ} (hr : 0 < r)
      (hf : ContDiffOn ℝ ∞ f (pastBall x r))
      hb ↦ show Nonempty (JointResidualLimits.OneSidedExtension f x) by
      let g := localized f x hr
      have hg : ContDiffOn ℝ ∞ g GenericEndpointExtension.openStrip := by
        intro w hw
        by_cases hs : w ∈ tsupport (localBump x hr)
        · have hB : w ∈ pastBall x r :=
            ⟨localBump_support x hr hs, hw.1.2, mem_univ _⟩
          exact (((localBump x hr).contDiff.contDiffAt).smul
            (hf.contDiffAt ((pastBall_open x r).mem_nhds hB))).contDiffWithinAt
        · exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : V)) w).congr_of_eventuallyEq
            (localized_zero_germ f x hr hs)).contDiffWithinAt
      have hgb : ∀ m, ∃ C, ∀ w ∈ GenericEndpointExtension.openStrip,
          ‖iteratedFDeriv ℝ m g w‖ ≤ C := localized_jets_bounded hr hf hb
      refine ⟨{
        value := GenericEndpointExtension.extension g hg hgb
        domain := ball ((1 : ℝ), x) (r / 4) ∩ {w | -1 < w.1}
        isOpen := isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
        mem := ⟨mem_ball_self (by positivity), by norm_num⟩
        smooth := (GenericEndpointExtension.extension_contDiff hg hgb).contDiffOn
        agrees := ?_ }⟩
      intro w hw
      have hC : w ∈ GenericEndpointExtension.openStrip :=
        ⟨⟨hw.1.2, hw.2.1⟩, mem_univ _⟩
      rw [GenericEndpointExtension.extension_eq hg hgb hC]
      have hc : localBump x hr w = 1 :=
        (localBump x hr).one_of_mem_closedBall (mem_closedBall.2 hw.1.1.le)
      simp [g, localized, hc, one_smul]) hr (hf.mono (fun w hw => (hA w hw).1))
  intro m
  obtain ⟨C, p, e, hm⟩ := hb m
  obtain ⟨K, _, hK⟩ := (fun {a : ℝ} ha (C p e : ℝ) ↦ show ∃ K, 0 ≤ K ∧ ∀ q ∈ Icc a 1,
        C * (1 + |log q|) ^ p * q ^ e ≤ K by
      have hne : ∀ q ∈ Icc a (1 : ℝ), q ≠ 0 := fun q hq => (ha.trans_le hq.1).ne'
      have hl : ContinuousOn (fun q => 1 + |log q|) (Icc a 1) :=
        continuousOn_const.add ((continuousOn_id.log hne).abs)
      have hD : ∀ q ∈ Icc a (1 : ℝ), (1 + |log q|) ≠ 0 := by grind
      have hc : ContinuousOn (fun q => C * (1 + |log q|) ^ p * q ^ e) (Icc a 1) :=
        (continuousOn_const.mul (hl.rpow_const (fun q hq => Or.inl (hD q hq)))).mul
          (continuousOn_id.rpow_const (fun q hq => Or.inl (hne q hq)))
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
      refine ⟨max K 0, le_max_right _ _, fun q hq => ?_⟩
      have hk : |C * (1 + |log q|) ^ p * q ^ e| ≤ K := by
        simpa [norm_eq_abs] using hK q hq
      exact (le_abs_self _).trans (hk.trans (le_max_left _ _))) (half_pos (EndpointCoordinates.endpointRoot_pos (2 * h) hx)) C p e
  refine ⟨K, fun w hw => ?_⟩
  have hs := hA w hw
  have hq1 : PhysicalWaveSum.physicalQ h w ≤ 1 := hs.1.2.le.trans hqbig
  exact (hm w hs.1 hs.2.2 hq1).trans (hK _ ⟨hs.2.1.le, hq1⟩)

end PhysicalExtensions

section Assembly

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Combine, for example, the existing base-gauge extension with the
separately derived extension of the finite initial correction. -/
noncomputable def addExtension {f g : SpaceTime → V} {x : Space}
    (ef : JointResidualLimits.OneSidedExtension f x)
    (eg : JointResidualLimits.OneSidedExtension g x) :
    JointResidualLimits.OneSidedExtension (fun w => f w + g w) x where
  value w := ef.value w + eg.value w
  domain := ef.domain ∩ eg.domain
  isOpen := ef.isOpen.inter eg.isOpen
  mem := ⟨ef.mem, eg.mem⟩
  smooth := (ef.smooth.mono inter_subset_left).add (eg.smooth.mono inter_subset_right)
  agrees := fun w hw => by
    change ef.value w + eg.value w = f w + g w
    rw [ef.agrees ⟨hw.1.1, hw.2⟩, eg.agrees ⟨hw.1.2, hw.2⟩]

theorem extension_add {f g : SpaceTime → V} {x : Space}
    (hf : Nonempty (JointResidualLimits.OneSidedExtension f x))
    (hg : Nonempty (JointResidualLimits.OneSidedExtension g x)) :
    Nonempty (JointResidualLimits.OneSidedExtension (fun w => f w + g w) x) :=
  hf.elim fun ef => hg.elim fun eg => ⟨addExtension ef eg⟩

/-- The constructed stage need only agree with the bounded model on its
actual validity region. The positive scale margin supplies the required
past neighborhood automatically. -/
theorem extension_of_eqOn_sublevel {h qbig} (hh : 0 < h) (hh1 : h < 1 / 2)
    {f g : SpaceTime → V} (he : EqOn f g (CutStageEstimates.physicalSublevel h qbig))
    {x : Space} (hx : x 2 ≠ 0)
    (hqx : EndpointCoordinates.endpointRoot (2 * h) (x 2) < qbig)
    (eg : Nonempty (JointResidualLimits.OneSidedExtension g x)) :
    Nonempty (JointResidualLimits.OneSidedExtension f x) := by
  obtain ⟨eg⟩ := eg
  apply MixedDiagonalExtensions.extension_of_eventuallyEq _ eg
  filter_upwards [self_mem_nhdsWithin,
    (MixedDiagonalExtensions.physicalQ_tendsto_endpoint hh hh1 hx).eventually (gt_mem_nhds hqx)] with w hw hq
  exact he ⟨hw.1, hq⟩

end Assembly

section FiniteInitialPieces

open ActualPhysicalStageBounds

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K : Type*}

end FiniteInitialPieces

end NavierStokes.OffplaneJetExtensions
