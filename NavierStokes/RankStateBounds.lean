module

public import NavierStokes.LocalRankDefect
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-!
# Actual moving-strip bounds for the rank increment

The input is the measured slow debt.  The rank coefficients are the explicit
normalized coordinate formulas, and the output is the literal variable-gauge
State increment.  A fixed containing shell is used only to estimate the
integral; the final class retains the original moving profile weight.
-/

namespace NavierStokes.RankStateBounds

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses MeanIncrementBounds

abbrev Plane := PressureStream.Plane
abbrev Point := MeanRankUpdate.ChartPoint

/-! ## Lifting the actual slow debt -/

noncomputable def slowProjection : Point →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane Plane).comp
    (ContinuousLinearMap.snd ℝ ℝ (Plane × Plane))

theorem norm_slowProjection_le : ‖slowProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x.2.1‖ ≤ 1 * ‖x‖
  simp [one_mul]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem slowClass_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : StripData Point) {U : Set Plane} (hU : IsOpen U)
    (hSU : ∀ x ∈ s.domain, x.2.1 ∈ U) {α} {f : ℕ → Plane → F}
    (hf : UnweightedClass (PhysicalMeanDomain.localSlowStripData U hU s.epsilon s.slow
      s.epsilon_pos s.epsilon_le_one s.one_le_slow) α f) :
    UnweightedClass s α (fun n x => f n x.2.1) := by
  refine ⟨fun _ _ _ => zero_le_one, ?_, ?_⟩
  · intro n
    exact ((hf.smooth n).comp_continuousLinearMap slowProjection).mono (fun x hx => hSU x hx)
  · intro m
    obtain ⟨C, hC, k, hb⟩ := hf.bounds m
    refine ⟨C, hC, k, ?_⟩
    intro n x hx j hj
    have hxu : slowProjection x ∈ U := hSU x hx
    have hA : IsOpen (slowProjection ⁻¹' U) := hU.preimage slowProjection.continuous
    have he := slowProjection.iteratedFDerivWithin_comp_right (hf.smooth n) hU.uniqueDiffOn
      hA.uniqueDiffOn hxu (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    change iteratedFDerivWithin ℝ j (f n ∘ slowProjection) (slowProjection ⁻¹' U) x =
      (iteratedFDerivWithin ℝ j (f n) U (slowProjection x)).compContinuousLinearMap
        (fun _ => slowProjection) at he
    rw [iteratedFDerivWithin_of_isOpen j hA hxu,
      iteratedFDerivWithin_of_isOpen (f := f n) j hU hxu] at he
    apply (show ‖iteratedFDeriv ℝ j (fun y => f n y.2.1) x‖ ≤
        ‖iteratedFDeriv ℝ j (f n) x.2.1‖ by
        change ‖iteratedFDeriv ℝ j (f n ∘ slowProjection) x‖ ≤ _
        rw [he]
        apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        simp [Finset.prod_const, Finset.card_univ]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) norm_slowProjection_le)).trans ((show ‖iteratedFDeriv ℝ j (f n) x.2.1‖ ≤ C * s.epsilon n ^ α * s.slow n ^ k by
        simpa [majorant, StripData.growth, PhysicalMeanDomain.localSlowStripData,
          MeanMomentBounds.slowStripData, inv_one, max_self, mul_one] using hb n x.2.1 hxu j hj).trans _)
    simpa [majorant, mul_one] using
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) k)
        (mul_nonneg hC (rpow_pos_of_pos (s.epsilon_pos n) α).le)

theorem debtClass_of_components s {α} {d : ℕ → Plane → Fin 3 → ℝ}
    (hd : ∀ i, UnweightedClass s α (fun n x => d n x i)) : UnweightedClass s α d := by
  have ht := MemClass.sum Finset.univ
    (fun i n x => (ContinuousLinearMap.single ℝ (fun _ => ℝ) i) (d n x i))
    (fun _ _ _ => zero_le_one)
    (fun i _ => (hd i).map (ContinuousLinearMap.single ℝ (fun _ => ℝ) i))
  rwa [(show (fun n x => ∑ i,
      (ContinuousLinearMap.single ℝ (fun _ => ℝ) i) (d n x i)) = d by
      funext n x i
      simp)] at ht

/-! ## Explicit normalized primitive data -/

/-- These are identities of input coefficients, not bounds on a constructed output. -/
structure NormalizedParameters (coord A B : ℝ) (r : CorrectionState.RankData Plane)
    (U : Set Plane) : Prop where
  length : ∀ n x, x ∈ U → r.length n x = VariableGaugeMean.qLength coord x
  velocity : ∀ n x, x ∈ U →
    r.velocity n x = MeanRankUpdate.chartQ coord (0, x, 0) ^ (-A)
  coefficient : ∀ n x, x ∈ U →
    r.coefficient n x = MeanRankUpdate.shapedAmplitude B (MeanRankUpdate.chartEta coord (0, x, 0))

noncomputable def normalizedData (coord A B lam a b : ℝ) : CorrectionState.RankData Plane where
  lambda := lam
  inner := a
  outer := b
  length := fun _ x => sqrt (MeanRankUpdate.chartQ coord (0, x, 0))
  velocity := fun _ x => MeanRankUpdate.chartQ coord (0, x, 0) ^ (-A)
  coefficient := fun _ x => MeanRankUpdate.shapedAmplitude B (MeanRankUpdate.chartEta coord (0, x, 0))

theorem normalizedData_parameters coord A B lam a b U :
    NormalizedParameters coord A B (normalizedData coord A B lam a b) U :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace NormalizedParameters

variable {coord A B : ℝ} {r : CorrectionState.RankData Plane} {U : Set Plane}
  (h : NormalizedParameters coord A B r U)

include h

theorem angular_eq (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    n {z : Point} (hz : z.2.1 ∈ U) :
    MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n) z =
      MeanRankUpdate.chartAngular coord A B r.lambda r.inner r.outer
        (CorrectionState.debt c u n ·.2.1) z := by
  change MeanRankUpdate.angularIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
    (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt c u n z.2.1) z.1 = _
  rw [h.length n _ hz, h.velocity n _ hz, h.coefficient n _ hz]
  rfl

theorem desired_eq (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    n {z : Point} (hz : z.2.1 ∈ U) :
    MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n) z =
      MeanRankUpdate.chartAxial coord A B r.lambda r.inner r.outer
        (CorrectionState.debt c u n ·.2.1) z := by
  change MeanRankUpdate.desiredAxialIncrement r.lambda (r.coefficient n z.2.1) r.inner r.outer
    (r.length n z.2.1) (r.velocity n z.2.1) (CorrectionState.debt c u n z.2.1) z.1 = _
  rw [h.length n _ hz, h.velocity n _ hz, h.coefficient n _ hz]
  rfl

end NormalizedParameters

/-! ## A fixed shell used for intermediate estimates -/

open LocalSignedRequest WeightedRadialPrimitive

theorem containingShell {coord a b} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b) :
    ∃ lo hi, 0 < lo ∧ lo < hi ∧ lo < sqrt U.qlo * a ∧ sqrt U.qhi * b < hi ∧
      (∀ x ∈ U.carrier, lo ≤ VariableGaugeMean.qLength coord x * a) ∧
      (∀ x ∈ U.carrier, VariableGaugeMean.qLength coord x * b ≤ hi) := by
  let lo := sqrt U.qlo * a / 2
  let hi := lo + sqrt U.qhi * b + 1
  have hC : 0 < sqrt U.qlo * a := mul_pos (sqrt_pos.2 U.qlo_pos) ha
  have hlo : 0 < lo := div_pos hC (by norm_num)
  have hA : lo < sqrt U.qlo * a := by dsimp [lo]; linarith
  have hb : 0 < b := ha.trans hab
  have hD : 0 ≤ sqrt U.qhi * b := mul_nonneg (sqrt_nonneg _) hb.le
  have hB : lo < hi := by dsimp [hi]; linarith
  have hhi : sqrt U.qhi * b < hi := by dsimp [hi]; linarith
  refine ⟨lo, hi, hlo, hB, hA, hhi, ?_, ?_⟩ <;> intro x hx
  · exact hA.le.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (U.q_mem x hx).1) ha.le)
  · exact (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (U.q_mem x hx).2) hb.le).trans hhi.le

section ActualSources

variable {coord A B cL cR : ℝ} (U : SlowRegion coord)
    {g : VariableGaugeMean.GaugeData Plane} {r : CorrectionState.RankData Plane}
    {c : CorrectionState.Context Point} {u : CorrectionState.State Point}
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hparam : NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hcL : 0 < cL) (hcR : 0 < cR)
    (hleft : lo < sqrt U.qlo * r.inner) (hright : sqrt U.qhi * r.outer < hi)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hg hparam hB hleft hright in
/-- The source classes follow from the measured debt and the actual
normalized rank inverse. Neither source class is a premise. -/
theorem rankSources_fixedClass {H}
    (hdebt : UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) H (CorrectionState.debt c u)) :
    MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen) H
      (fun n => MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)) ∧
    MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen) H
      (fun n => MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n)) := by
  let st := PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen
  have hr := MeanRankUpdate.rank_update_meanClass (A := A) (B := B) (lam := r.lambda)
    st U.coord_pos U.coord_lt_one hg.inner_pos hg.inner_lt_outer hB U.qlo_pos
    (fun x hx => U.time_pos x.2.1 hx.2) (fun x hx => U.q_mem x.2.1 hx.2)
    (fun x hx => ⟨hx.1.1.le, hx.1.2.le⟩) ((fun {lo hi a b qlo qhi cL cR : ℝ}
        hlo hcL hcR
        (ε L : ℕ → ℝ) hε hεone hL
        U hU
        (hleft : lo < sqrt qlo * a) (hright : sqrt qhi * b < hi) ↦ show ∃ δ, 0 < δ ∧ ∀ p ∈ (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR
          ε L hε hεone hL U hU).domain,
          p ∈ MeanRankUpdate.supportBand a b qlo qhi →
            δ ≤ (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL U hU).zeta p by
        let base : StripData Point := logStripData lo hi cL cR hlo hcL hcR ε L hε hεone hL
        have hmem : ∀ R ∈ Icc (sqrt qlo * a) (sqrt qhi * b), R ∈ Ioo lo hi :=
          fun R hR => ⟨hleft.trans_le hR.1, hR.2.trans_lt hright⟩
        obtain ⟨δ, hδ, hbound⟩ := IsCompact.exists_forall_le' isCompact_Icc (base.zeta_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun R hR => hmem R hR) : ContinuousOn (fun R => base.zeta (R, 0))
            (Icc (sqrt qlo * a) (sqrt qhi * b)))
          (fun R hR => zeta_pos cL cR (logPosition_mem hlo (hmem R hR)))
        exact ⟨δ, hδ, fun p _ hp => hbound p.1 hp⟩) hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen hleft hright) (slowClass_lift st U.isOpen (fun _ hx => hx.2) hdebt)
  exact ⟨MeanRankUpdate.meanClass_congr_on hr.1 (fun n x hx => hparam.angular_eq c u n hx.2),
    MeanRankUpdate.meanClass_congr_on hr.2 (fun n x hx => hparam.desired_eq c u n hx.2)⟩

end ActualSources

section MovingTransfer

variable {coord a b inner outer lo hi cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hlo : 0 < lo) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hleft : a < inner) (hright : outer < b)

include hlo hleft hright in
/-- The intermediate fixed shell is removed using actual reserved moving
support and full local band jets. -/
theorem fixedClass_to_moving {H} {f : ℕ → Point → ℝ}
    (hf : LocalRankDefect.LocalShell lo hi U.carrier f)
    (hs : ∀ n, VariableGaugeMean.SupportedGauge inner outer (VariableGaugeMean.qLength coord) U.carrier (f n))
    (hclass : MeanClass (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR
      ε L hε hεone hL U.carrier U.isOpen) H f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) H f :=
  VariableGaugeMean.localBandJets_meanClass_of_gaugeInteriorSupport U ha hcL hcR ε L hε hεone hL
    hleft hright hf.smooth hs
    (PhysicalMeanDomain.meanClass_localBandJets hlo hcL hcR ε L hε hεone hL U.carrier U.isOpen
      hf.smooth hf.supported hclass)

end MovingTransfer

section ActualIncrement

variable {coord A B cL cR : ℝ} (U : SlowRegion coord)
    (g : VariableGaugeMean.GaugeData Plane) (r : CorrectionState.RankData Plane)
    (ha : 0 < g.radial.inner) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hparam : NormalizedParameters coord A B r U.carrier) (hB : B ≠ 0)
    (hleft : g.radial.inner < r.inner) (hright : r.outer < g.radial.outer)
    (axial : Plane × Plane)

include hg hparam hB hleft hright

/-- The literal variable-gauge rank State update is bounded directly from
the measured slow debt. The radial field gains its actual epsilon factor. -/
theorem rankIncrementState_bounds {H}
    (heps : BandBound (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR
      ε L hε hεone hL) 1 c.operators.epsilon)
    (hdebt : UnweightedClass (PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen
      ε L hε hεone hL) H (CorrectionState.debt c u)) :
    IncrementBounds (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR
      ε L hε hεone hL) H (VariableGaugeMean.rankIncrementState g r axial c u) := by
  obtain ⟨lo, hi, hlo, hD, hJ, hI, hK, hM⟩ := containingShell U hg.inner_pos hg.inner_lt_outer
  have hF (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : lo ≤ r.length n x * r.inner := by grind [hparam.length n x hx]
  have hG (n : ℕ) (x : Plane) (hx : x ∈ U.carrier) : r.length n x * r.outer ≤ hi := by grind [hparam.length n x hx]
  have hE := rankSources_fixedClass U hg hparam hB hlo hcL hcR hJ hI ε L hε hεone hL hdebt
  have hA := LocalRankDefect.RankGeometry.increment_bounds hlo hD hcL hcR ε L hε hεone hL
    U.carrier U.isOpen hg hF hG axial hE.1 hE.2 (heps : BandBound (PhysicalMeanDomain.localStripData lo hi cL cR hlo hcL hcR
      ε L hε hεone hL U.carrier U.isOpen) 1 c.operators.epsilon)
  have hC := hg.increment_localTriple hlo hD U.isOpen hF hG axial
  have hH (n : ℕ) := hg.increment_supportedGauge hlo hD U.isOpen hF hG axial n
  exact ⟨fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hC.radial (fun n ↦ show VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).radial n) by
      intro z hz hn
      have hh := (hH n).1 z hz hn
      rwa [hparam.length n _ hz] at hh) hA.radial,
    fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hC.angular (fun n ↦ show VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).angular n) by
        intro z hz hn
        have hh := (hH n).2.1 z hz hn
        rwa [hparam.length n _ hz] at hh) hA.angular,
    fixedClass_to_moving U ha hlo hcL hcR ε L hε hεone hL hleft hright hC.axial (fun n ↦ show VariableGaugeMean.SupportedGauge r.inner r.outer
      (VariableGaugeMean.qLength coord) U.carrier
      ((VariableGaugeMean.rankIncrementState g r axial c u).axial n) by
        intro z hz hn
        have hh := (hH n).2.2 z hz hn
        rwa [hparam.length n _ hz] at hh) hA.axial⟩

end ActualIncrement

end

end NavierStokes.RankStateBounds
