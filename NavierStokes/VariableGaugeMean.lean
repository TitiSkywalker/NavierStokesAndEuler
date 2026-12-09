module

public import NavierStokes.LocalSignedRequest
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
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
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.MeanChartCompatibility
public import NavierStokes.PhysicalMeanDomain
open Real

@[expose] public section

/-!
# The actual similarity-dependent mean gauge

The endpoints are multiplied by the actual `sqrt(q)`.  The cutoff and
normalized density are defined explicitly, and the primitive is the existing
integral operator evaluated with those endpoints on each slow fiber.

The estimates use the moving profile `R / sqrt(q)` and the full ordinary
Fréchet derivatives.  Their constants are uniform in the source family and
the radial transport frequency.  The exact cutoff alias is retained.

The final State theorems derive pressure, pressure-change and temporal
increment classes from the actual input fields on the valid slow domain.
The common torus index and its bounded gap from the native index remain
explicit.  This module does not assert arbitrary-power alias decay.
-/

namespace NavierStokes.VariableGaugeMean

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Interval BigOperators

section Scale

theorem physicalCutoff_scale {l a b} (hl : 0 < l) (ha : 0 < a) (hab : a < b)
    d r :
    RadialPullback.physicalCutoff d (l * a) (l * b) (l * r) =
      RadialPullback.physicalCutoff d a b r := by
  unfold RadialPullback.physicalCutoff
  rw [(fun {l a : ℝ} (hl : 0 < l) (ha : 0 < a) (d r : ℝ) ↦ show RadialPullback.powerChart d (l * a) (l * r) = l ^ d * RadialPullback.powerChart d a r by
      unfold RadialPullback.powerChart
      rw [show l * a / 4 = l * (a / 4) by ring, (fun {l : ℝ} (hl : l ≠ 0) (a r : ℝ) ↦ show RadialPullback.positiveRadius (l * a) (l * r) = l * RadialPullback.positiveRadius a r by
          unfold RadialPullback.positiveRadius
          rw [show l * r - l * a = l * (r - a) by ring, mul_div_mul_left _ _ hl]
          ring) hl.ne',
        mul_rpow hl.le (RadialPullback.positiveRadius_pos (by positivity) r).le]) hl ha, mul_rpow hl.le ha.le,
    mul_rpow hl.le (ha.trans hab).le]
  exact MeanChartCompatibility.interiorCutoff_scale (rpow_pos_of_pos hl d).ne' _ _ _

end Scale

section Gauge

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def radialRatio (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ := z.1 / ell z.2.1

noncomputable def cutoff (d a b : ℝ) (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalCutoff d a b (radialRatio ell z)

noncomputable def density (a b : ℝ) (hab : a < b) (ell : S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  (ell z.2.1)⁻¹ * PressureStream.rho a b hab (radialRatio ell z)

noncomputable def SupportedGauge (a b : ℝ) (ell : S → ℝ) (U : Set S)
    (f : PressureStream.Lift S → ℝ) : Prop :=
  ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b)

/-- Genuine integral with the actual endpoints on this slow fiber. -/
noncomputable def compactPrimitive (d a b M : ℝ) (ell : S → ℝ) (v : PressureStream.Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z

noncomputable def pressureSource (a b : ℝ) (hab : a < b) (ell : S → ℝ)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  f z - density a b hab ell z * PressureStream.pressureMass f z.2.1

noncomputable def meanPressure (d a b M : ℝ) (hab : a < b) (ell : S → ℝ)
    (v : PressureStream.Plane) (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  compactPrimitive d a b M ell v (pressureSource a b hab ell f)

noncomputable def streamPotential (d a b M : ℝ) (ell : S → ℝ) (v : PressureStream.Plane)
    (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  PressureStream.divideRadius (compactPrimitive d a b M ell v (PressureStream.weightedSource f))

noncomputable def compactAlias (d a b M : ℝ) (ell : S → ℝ) (v : PressureStream.Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  RadialPullback.physicalAlias d (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem cutoff_eq_scaled {a b} (ha : 0 < a) (hab : a < b) d
    ell (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    cutoff d a b ell z =
      RadialPullback.physicalCutoff d (ell z.2.1 * a) (ell z.2.1 * b) z.1 := by
  have h := physicalCutoff_scale hl ha hab d (z.1 / ell z.2.1)
  rw [mul_div_cancel₀ _ hl.ne'] at h
  exact h.symm

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem density_eq_scaled {a b} hab ell
    (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    density a b hab ell z = PressureStream.rho (ell z.2.1 * a) (ell z.2.1 * b)
      (mul_lt_mul_of_pos_left hab hl) z.1 := by
  have h := MeanChartCompatibility.rho_scale hl hab (z.1 / ell z.2.1)
  rw [mul_div_cancel₀ _ hl.ne'] at h
  exact h.symm

theorem radialRatio_contDiffOn {ell} {U : Set S}
    (hl : ContDiffOn ℝ ∞ ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (radialRatio ell) (PhysicalMeanDomain.slowDomain U) :=
  contDiffOn_fst.div (hl.comp contDiffOn_snd.fst (fun _ hs => hs)) (fun _ hs => (hp _ hs).ne')

theorem cutoff_contDiffOn {a} (ha : 0 < a) d b {ell} {U : Set S}
    (hl : ContDiffOn ℝ ∞ ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (cutoff d a b ell) (PhysicalMeanDomain.slowDomain U) :=
  (RadialPullback.physicalCutoff_contDiff ha d b).comp_contDiffOn (radialRatio_contDiffOn hl hp)

theorem density_contDiffOn {a b} hab {ell} {U : Set S}
    (hl : ContDiffOn ℝ ∞ ell U) (hp : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (density a b hab ell) (PhysicalMeanDomain.slowDomain U) :=
  ((hl.comp contDiffOn_snd.fst (fun _ hs => hs)).inv (fun _ hs => (hp _ hs).ne')).mul
    ((PressureStream.rho_contDiff a b hab).comp_contDiffOn (radialRatio_contDiffOn hl hp))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem density_supported {a b} hab ell (U : Set S)
    (hl : ∀ s ∈ U, 0 < ell s) : SupportedGauge a b ell U (density a b hab ell) := by
  intro z hz hn
  rw [density_eq_scaled hab ell z (hl _ hz)] at hn
  exact PressureStream.rho_support _ _ _ hn

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_supported {a b} hab {ell} {U}
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : SupportedGauge a b ell U f) : SupportedGauge a b ell U (pressureSource a b hab ell f) := by
  intro z hz hn
  by_contra hA
  exact hn (by simp [pressureSource, (show f z = 0 by by_contra he; exact hA (hf z hz he)), (show density a b hab ell z = 0 by
      by_contra he
      exact hA (density_supported hab ell U hl z hz he))])

end Gauge

section ActualQ

open TorusInverse

/-- Slow variables in this module follow the rank/domain convention `(T,Z)`. -/
noncomputable def qLength (coord : ℝ) (s : Plane) : ℝ :=
  sqrt (SimilarityCoordinates.coordinateQ coord s)

theorem qLength_pos {coord} (hc : 0 < coord) (hc1 : coord < 1)
    {s} (hs : 0 < s.1) : 0 < qLength coord s := sqrt_pos.2 (SimilarityCoordinates.coordinateQ_spec hc hc1 hs).1

theorem qLength_contDiffOn {coord} (hc : 0 < coord) (hc1 : coord < 1) :
    ContDiffOn ℝ ∞ (qLength coord) {s | 0 < s.1} := by
  intro s hs
  exact ((SimilarityCoordinates.coordinateQ_smooth hc hc1 hs).sqrt
    (SimilarityCoordinates.coordinateQ_spec hc hc1 hs).1.ne').contDiffWithinAt

end ActualQ

section AnchorReference

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def physicalPast (d c M : ℝ) (v : E) (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  TransportPrimitive.pastIntegral M v (RadialPullback.normalizeSource d c f)
    (RadialPullback.liftChart (RadialPullback.powerChart d c) z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalizeSource_anchor_eq {c a b d} (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) (hd : 0 < d) {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialPullback.normalizeSource d c f = RadialPullback.normalizeSource d a f := by
  have ha : 0 < a := hc.trans_le hca
  have hcb : c < b := hca.trans_lt hab
  have hcs : RadialAlias.RadiallySupported c b f := fun z hz =>
    ⟨hca.trans (hs hz).1, (hs hz).2⟩
  funext z
  by_cases hz : 0 < z.1
  · rw [RadialPullback.normalizeSource_eq_formula hc hcb hd hz hcs,
      RadialPullback.normalizeSource_eq_formula ha hab hd hz hs]
  · rw [TransportPrimitive.radial_zero_of_lt (RadialPullback.normalizeSource_supported hc hcb hd hcs)
      ((le_of_not_gt hz).trans_lt (rpow_pos_of_pos hc d)),
      TransportPrimitive.radial_zero_of_lt (RadialPullback.normalizeSource_supported ha hab hd hs)
        ((le_of_not_gt hz).trans_lt (rpow_pos_of_pos ha d))]

theorem powerChart_anchor_lt {c a d R} (hc : 0 < c) (hca : c ≤ a) (hd : 0 < d)
    (hR : R < a) : RadialPullback.powerChart d c R < a ^ d := by
  apply rpow_lt_rpow (RadialPullback.positiveRadius_pos (by positivity) R).le _ hd
  exact RadialPullback.positiveRadius_lt (by positivity) (by linarith) hR

/-- Changing the auxiliary regularization radius leaves the actual primitive
unchanged; only the compactification cutoff remains. -/
theorem physicalCompact_reference {c a b d M} (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) (hd : 0 < d) v {f}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × E) :
    RadialPullback.physicalCompact d a b M v f z = physicalPast d c M v f z -
      RadialPullback.physicalCutoff d a b z.1 * PressureStream.physicalTotal d c M v f z := by
  have ha : 0 < a := hc.trans_le hca
  have he := normalizeSource_anchor_eq hc hca hab hd hs
  by_cases hz : a ≤ z.1
  · unfold RadialPullback.physicalCompact RadialPullback.pullback TransportPrimitive.compactIntegral
      physicalPast PressureStream.physicalTotal RadialPullback.physicalCutoff RadialPullback.liftChart
    simp [comp_apply, smul_eq_mul]
    rw [RadialPullback.powerChart_eq ha (by linarith) d,
      RadialPullback.powerChart_eq hc (by linarith) d, he]
  · have hlt : z.1 < a := lt_of_not_ge hz
    rw [TransportPrimitive.radial_zero_of_lt
      (RadialPullback.physicalCompact_supported ha hab hd hf hs M v) hlt,
      RadialPullback.physicalCutoff_zero_left ha hab hd hlt, zero_mul, sub_zero]
    unfold physicalPast
    rw [he]
    exact (TransportPrimitive.pastIntegral_eq_zero_of_le
      (RadialPullback.normalizeSource_contDiff ha hd hf).continuous
      (RadialPullback.normalizeSource_supported ha hab hd hs) _
      (powerChart_anchor_lt hc hca hd hlt).le).symm

theorem physicalPast_contDiff {c e d M} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    v {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported c e f) : ContDiff ℝ ∞ (physicalPast d c M v f) :=
  RadialPullback.pullback_contDiff hc d
    (TransportPrimitive.pastIntegral_contDiff (RadialPullback.normalizeSource_contDiff hc hd hf)
      (RadialPullback.normalizeSource_supported hc hce hd hs))

theorem physicalTotal_contDiff {c e d M} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    v {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported c e f) :
    ContDiff ℝ ∞ (PressureStream.physicalTotal d c M v f) :=
  RadialPullback.pullback_contDiff hc d
    (TransportPrimitive.totalIntegral_contDiff (RadialPullback.normalizeSource_contDiff hc hd hf)
      (RadialPullback.normalizeSource_supported hc hce hd hs))

end AnchorReference

section LocalGauge

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem compactPrimitive_fiberLocal d a b M (ell : S → ℝ) v :
    PhysicalMeanDomain.FiberLocal (compactPrimitive d a b M ell v) := by
  intro f g s he r Y
  exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell s * a) (ell s * b) M v f g s he r Y

theorem physicalPast_fiberLocal d c M v :
    PhysicalMeanDomain.FiberLocal (physicalPast d c M ((0 : S), v)) := by
  intro f g s he r Y
  simp [physicalPast, TransportPrimitive.pastIntegral, TransportPrimitive.shift,
    RadialPullback.normalizeSource, RadialPullback.liftChart, he]

theorem physicalTotal_fiberLocal d c M v :
    PhysicalMeanDomain.FiberLocal (PressureStream.physicalTotal d c M ((0 : S), v)) := by
  intro f g s he r Y
  simp [PressureStream.physicalTotal, TransportPrimitive.totalIntegral, TransportPrimitive.shift,
    RadialPullback.normalizeSource, RadialPullback.liftChart, he]

theorem freezeSlow_contDiff {U} (hU : IsOpen U) {s} (hs : s ∈ U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) :
    ContDiff ℝ ∞ (PhysicalMeanDomain.freezeSlow s f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (hf.contDiffAt ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hs)).comp z (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd) : ContDiff ℝ ∞ (fun z : PressureStream.Lift S => (z.1, (s, z.2.2)))).contDiffAt

theorem compactPrimitive_reference {c a b d M} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) ell v
    {U} (hU : IsOpen U) (hl : ∀ s ∈ U, 0 < ell s)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    z (hz : z.2.1 ∈ U) :
    compactPrimitive d a b M ell v f z = physicalPast d c M ((0 : S), v) f z -
      cutoff d a b ell z * PressureStream.physicalTotal d c M ((0 : S), v) f z := by
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have he (r : ℝ) (Y : PressureStream.Plane) : g (r, (z.2.1, Y)) = f (r, (z.2.1, Y)) := rfl
  have hp := physicalCompact_reference (M := M) hc (hleft _ hz) (mul_lt_mul_of_pos_left hab (hl _ hz))
    hd ((0 : S), v) (freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ g) (show RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g by
        intro p hp
        exact hs (p.1, (z.2.1, p.2.2)) hz hp) z
  rw [PhysicalMeanDomain.physicalCompact_fiberLocal d _ _ M v g f z.2.1 he z.1 z.2.2,
    physicalPast_fiberLocal d c M v g f z.2.1 he z.1 z.2.2,
    physicalTotal_fiberLocal d c M v g f z.2.1 he z.1 z.2.2,
    ← cutoff_eq_scaled ha hab d ell z (hl _ hz)] at hp
  exact hp

variable [FiniteDimensional ℝ S]

theorem physicalTotal_contDiffOn {c e d M} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    v {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn c e U f) :
    ContDiffOn ℝ ∞ (PressureStream.physicalTotal d c M ((0 : S), v) f)
      (PhysicalMeanDomain.slowDomain U) :=
  (physicalTotal_fiberLocal d c M v).contDiffOn_of_supported
    (fun _ hf hs => physicalTotal_contDiff hc hce hd ((0 : S), v) hf hs) hU hf hs

theorem compactPrimitive_contDiffOn {c e a b d M} (hc : 0 < c) (hce : c < e)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    {ell} {U} (hU : IsOpen U) (hell : ContDiffOn ℝ ∞ ell U)
    (hl : ∀ s ∈ U, 0 < ell s) (hleft : ∀ s ∈ U, c ≤ ell s * a)
    (hright : ∀ s ∈ U, ell s * b ≤ e) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    ContDiffOn ℝ ∞ (compactPrimitive d a b M ell v f) (PhysicalMeanDomain.slowDomain U) := by
  have hA : PhysicalMeanDomain.SupportedOn c e U f := by
    intro z hz hn
    exact ⟨(hleft _ hz).trans (hs z hz hn).1, (hs z hz hn).2.trans (hright _ hz)⟩
  apply (((fun {c e d M : ℝ} hc hce hd
        v {U : Set S} hU {f : PressureStream.Lift S → ℝ}
        hf
        (hs : PhysicalMeanDomain.SupportedOn c e U f) ↦ (((physicalPast_fiberLocal d c M v).contDiffOn_of_supported
        (fun _ hf hs => physicalPast_contDiff hc hce hd ((0 : S), v) hf hs) hU hf hs) : ContDiffOn ℝ ∞ (physicalPast d c M ((0 : S), v) f) (PhysicalMeanDomain.slowDomain U))) (M := M) hc hce hd v hU hf hA).sub
      ((cutoff_contDiffOn ha d b hell hl).mul (physicalTotal_contDiffOn (M := M) hc hce hd v hU hf hA))).congr
  intro z hz
  exact compactPrimitive_reference hc ha hab hd ell v hU hl hleft hf hs z hz

end LocalGauge

section IntegralJets

open WeightedRadialPrimitive

theorem logWeight_zero_zero {a b R} (ha : 0 < a) (hR : R ∈ Ioo a b) :
    logWeight 0 0 a b 0 R = 1 := by
  have hx := logPosition_mem ha hR
  simp [logWeight, weight, zeta, FlatCutoff.edge_of_pos _ hx.1,
    FlatCutoff.edge_of_pos _ (sub_pos.2 hx.2)]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem normalizeSource_unweighted_fiber {c e d} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) m :
    ∃ K, 0 ≤ K ∧ ∀ (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → ∀ A, 0 ≤ A → ∀ s,
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ z : PressureStream.Lift S, z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (RadialPullback.normalizeSource d c f) z‖ ≤ K * A := by
  obtain ⟨K, hK, hb⟩ := PhysicalMeanDomain.normalizeSource_finiteJets_fiber
    (S := S) (V := ℝ) hc hce hd 0 0 0 m
  refine ⟨K, hK, ?_⟩
  intro f hf hs A hA s hin z hz j hj
  by_cases hR : z.1 ∈ Ioo (c ^ d) (e ^ d)
  · have h := hb f hf A hA s (fun j hj R hR Y => by
            simpa [logWeight_zero_zero hc hR, mul_one] using hin j hj R hR Y) z hR hz j hj
    simpa [mul_zero, logWeight_zero_zero (rpow_pos_of_pos hc d) hR, mul_one] using h
  · simp only [MeanMomentBounds.supported_zero_outside_open (TransportPrimitive.iteratedFDeriv_contDiff (RadialPullback.normalizeSource_contDiff hc hd hf) j).continuous (TransportPrimitive.iteratedFDeriv_supported (RadialPullback.normalizeSource_supported hc hce hd hs) j) hR, norm_zero]
    exact mul_nonneg hK hA

theorem transportIntegrals_jet_bound_fiber {c e M A} (hce : c ≤ e)
    v {f : PressureStream.Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported c e f) s j
    (hin : ∀ R ∈ Icc c e, ∀ Y,
      ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A)
    (z : PressureStream.Lift S) (hz : z.2.1 = s) :
    ‖iteratedFDeriv ℝ j (TransportPrimitive.pastIntegral M ((0 : S), v) f) z‖ ≤ A * (e - c) ∧
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), v) f) z‖ ≤ A * (e - c) := by
  let g := iteratedFDeriv ℝ j f
  have hgc := PhysicalMeanDomain.freezeSlow_continuous ((TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous : Continuous g) z.2.1
  have hss := PhysicalMeanDomain.freezeSlow_supported (TransportPrimitive.iteratedFDeriv_supported hs j) z.2.1
  have hb : ∀ R ∈ Icc c e, ∀ Y,
      ‖PhysicalMeanDomain.freezeSlow z.2.1 g (R, Y)‖ ≤ A := by
    intro R hR Y
    change ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y.2))‖ ≤ A
    rw [hz]
    exact hin R hR Y.2
  constructor
  · rw [TransportPrimitive.iteratedFDeriv_pastIntegral hf hs,
      ← PhysicalMeanDomain.pastIntegral_freeze M v g z]
    exact TransportPrimitive.pastIntegral_norm_le hce hgc hss hb z
  · rw [TransportPrimitive.iteratedFDeriv_totalIntegral hf hs,
      ← PhysicalMeanDomain.totalIntegral_freeze M v g z]
    exact TransportPrimitive.totalIntegral_norm_le hce hgc hss hb z

/-- The integration and physical radial pullback cost is uniform in the
transport frequency. Every input and output derivative is an actual joint jet. -/
theorem physicalIntegrals_finiteJets_fiber {c e d} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) rlo rhi m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift S → ℝ),
      ContDiff ℝ ∞ f → RadialAlias.RadiallySupported c e f → ∀ A, 0 ≤ A → ∀ s,
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Icc rlo rhi → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (physicalPast d c M ((0 : S), v) f) z‖ ≤ K * A ∧
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), v) f) z‖ ≤ K * A := by
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_unweighted_fiber (S := S) hc hce hd m
  obtain ⟨KP, hKP, hbP⟩ := RadialPullback.radial_comp_finiteJets_uniform
    (E := S × PressureStream.Plane) (V := ℝ) rlo rhi (RadialPullback.powerChart_contDiff hc d) m
  have hC : 0 ≤ e ^ d - c ^ d := sub_nonneg.2 (rpow_le_rpow hc.le hce.le hd.le)
  refine ⟨KP * KN * (e ^ d - c ^ d), mul_nonneg (mul_nonneg hKP hKN) hC, ?_⟩
  intro M v f hf hs A hA s hin z hR hz j hj
  have hN := RadialPullback.normalizeSource_contDiff hc hd hf
  have hsN := RadialPullback.normalizeSource_supported hc hce hd hs
  have hB : 0 ≤ KN * A * (e ^ d - c ^ d) := mul_nonneg (mul_nonneg hKN hA) hC
  have hI (w : PressureStream.Lift S) (hw : w.2.1 = s) (j : ℕ) (hj : j ≤ m) :=
    transportIntegrals_jet_bound_fiber (M := M) (rpow_le_rpow hc.le hce.le hd.le)
      v hN hsN s j (fun R _ Y => hbN f hf hs A hA s hin (R, (s, Y)) rfl j hj) w hw
  constructor
  · convert! (hbP (TransportPrimitive.pastIntegral M ((0 : S), v) (RadialPullback.normalizeSource d c f))
      (TransportPrimitive.pastIntegral_contDiff hN hsN) z hR _ hB
      (fun j hj => (hI (RadialPullback.liftChart (RadialPullback.powerChart d c) z) hz j hj).1) j hj) using 1
    ring
  · convert! (hbP (TransportPrimitive.totalIntegral M ((0 : S), v) (RadialPullback.normalizeSource d c f))
      (TransportPrimitive.totalIntegral_contDiff hN hsN) z hR _ hB
      (fun j hj => (hI (RadialPullback.liftChart (RadialPullback.powerChart d c) z) hz j hj).2) j hj) using 1
    ring

end IntegralJets

section StateConstructors

structure GaugeData (S : Type) where
  radial : CorrectionState.ReconstructionData
  length : ℕ → S → ℝ

/-- The actual similarity gauge in every normalized chart. -/
noncomputable def similarityGauge (h d a b M : ℝ) (hab : a < b) (index : ℕ → ℕ) :
    GaugeData PressureStream.Plane where
  radial :=
    { exponent := d, inner := a, outer := b, inner_lt_outer := hab,
      frequency := fun n => MeanChartCompatibility.radialFrequency h n (index n) d M,
      radialDirection := TorusInverse.vector .radial }
  length := fun _ => qLength (2 * h)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def reconstructState (g : GaugeData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State (PressureStream.Lift S) :=
  { u with
    pressure := fun n =>
      meanPressure g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        g.radial.inner_lt_outer (g.length n) g.radial.radialDirection (u.gr c n) }

noncomputable def pressureAliasState (g : GaugeData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.Oscillation (PressureStream.Lift S) :=
  fun n p => ![-compactAlias g.radial.exponent g.radial.inner g.radial.outer
    (g.radial.frequency n) (g.length n) g.radial.radialDirection
    (pressureSource g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n) (u.gr c n)) p.1, 0, 0]

noncomputable def temporalPotential (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) : PressureStream.Lift S → ℝ :=
  streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
    (g.length n) g.radial.radialDirection (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n))

noncomputable def temporalIncrementState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × PressureStream.Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : MeanIncrementBounds.Triple (PressureStream.Lift S) where
  radial := fun n => PressureStream.streamBeta (c.operators.epsilon n • axial) (temporalPotential g h index c u n)
  angular := fun n => MeanChartCompatibility.temporalAtIndex h n (index n) (u.thetaResidual c n)
  axial := fun n => PressureStream.streamGamma
    (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n)) ((0 : S), g.radial.radialDirection)
    (temporalPotential g h index c u n)

noncomputable def temporalAxialDifference (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) (z : PressureStream.Lift S) : ℝ :=
  MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n) z -
    PressureStream.streamGamma (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : S), g.radial.radialDirection) (temporalPotential g h index c u n) z

noncomputable def temporalAliasState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.Oscillation (PressureStream.Lift S) :=
  fun n p => ![0, 0, -c.operators.fastTime (temporalAxialDifference g h index c u) n p.1]

noncomputable def temporalStageState (g : GaugeData S) (h : ℝ) (index : ℕ → ℕ)
    (axial : S × PressureStream.Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State (PressureStream.Lift S) :=
  reconstructState g c (u.addIncrement (temporalIncrementState g h index axial c u) 0 0 0
    ⟨0, 0, temporalAliasState g h index c u⟩)

noncomputable def rankPotential (g : GaugeData S) (r : CorrectionState.RankData S)
    (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) (n : ℕ) : PressureStream.Lift S → ℝ :=
  streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
    (g.length n) g.radial.radialDirection (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r c u n))

noncomputable def rankIncrementState (g : GaugeData S) (r : CorrectionState.RankData S)
    (axial : S × PressureStream.Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : MeanIncrementBounds.Triple (PressureStream.Lift S) where
  radial := fun n => PressureStream.streamBeta (c.operators.epsilon n • axial) (rankPotential g r c u n)
  angular := fun n => MeanRankUpdate.slowLift (CorrectionState.rankAngular r c u n)
  axial := fun n => PressureStream.streamGamma
    (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n)) ((0 : S), g.radial.radialDirection)
    (rankPotential g r c u n)

noncomputable def rankStageState (g : GaugeData S) (r : CorrectionState.RankData S)
    (axial : S × PressureStream.Plane) (c : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State (PressureStream.Lift S) :=
  reconstructState g c (u.addIncrement (rankIncrementState g r axial c u) 0 0 0 CorrectionState.ExcludedErrors.zero)

end StateConstructors

section GaugeNaturality

open MeanChartCompatibility

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_eq_fixed {a b} hab ell
    f (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) :
    pressureSource a b hab ell f z = PressureStream.pressureSource (ell z.2.1 * a) (ell z.2.1 * b)
      (mul_lt_mul_of_pos_left hab hl) f z := by
  unfold pressureSource PressureStream.pressureSource
  rw [density_eq_scaled hab ell z hl]

theorem meanPressure_eq_fixed {a b} hab d M ell
    v f (z : PressureStream.Lift S)
    (hl : 0 < ell z.2.1) :
    meanPressure d a b M hab ell v f z = PressureStream.meanPressure d
      (ell z.2.1 * a) (ell z.2.1 * b) M (mul_lt_mul_of_pos_left hab hl) v f z := by
  unfold meanPressure compactPrimitive PressureStream.meanPressure
  exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b) M v
    _ _ z.2.1 (fun r Y => pressureSource_eq_fixed hab ell f (r, (z.2.1, Y)) hl) z.1 z.2.2

theorem streamPotential_eq_fixed d a b M ell
    v f z :
    streamPotential d a b M ell v f z = PressureStream.streamPotential d
      (ell z.2.1 * a) (ell z.2.1 * b) M ((0 : S), v) f z := by aesop

theorem meanPressure_congr_endpoints {a b a' b'} {hab} {hab'}
    (ha : a = a') (hb : b = b') d M v
    f (z : PressureStream.Lift S) :
    PressureStream.meanPressure d a b M hab v f z =
      PressureStream.meanPressure d a' b' M hab' v f z := by
  subst a'
  subst b'
  rfl

/-- Naturality on a single genuine slow fiber.  The source is only required
to be smooth and periodic on its open physical slow domain. -/
theorem meanPressure_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    hab (hd : 0 < d) P k (M N u : ℝ)
    (v w : PressureStream.Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    ell ell' {U} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) (hs : SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    meanPressure d a b M hab ell v (coverPull l P k u f) z =
      (u / l) * meanPressure d a b N hab ell' w f
        (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
  have hgs : RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g := by
    intro p hne
    have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
    rw [hell] at h
    simp [mul_assoc] at h
    exact h
  have he (r : ℝ) (Y : PressureStream.Plane) : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y)) := rfl
  have hB : l * (ell z.2.1 * a) = ell' (P z.2.1) * a := by rw [hell]; ring
  have hC : l * (ell z.2.1 * b) = ell' (P z.2.1) * b := by rw [hell]; ring
  have ht := MeanChartCompatibility.meanPressure_coverPull hl (mul_pos hzl ha)
    (mul_lt_mul_of_pos_left hab hzl) hd P k M N u v w hshift (freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ g) (show PressureStream.TorusPeriodicLift g by
        intro r s Y j
        exact hp r (P z.2.1) hz Y j) hgs z
  have hA : 0 < ell' (P z.2.1) := by rw [hell]; exact mul_pos hl hzl
  rw [meanPressure_eq_fixed hab d M ell v _ z hzl,
    meanPressure_eq_fixed hab d N ell' w f _ hA]
  change _ = (u / l) * PressureStream.meanPressure d (l * (ell z.2.1 * a))
    (l * (ell z.2.1 * b)) N _ w g (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) at ht
  rw [(PhysicalMeanDomain.meanPressure_fiberLocal d _ _ M _ v
      (coverPull l P k u g) (coverPull l P k u f) z.2.1 (fun _ _ => rfl) z.1 z.2.2 : PressureStream.meanPressure d (ell z.2.1 * a) (ell z.2.1 * b) M
      (mul_lt_mul_of_pos_left hab hzl) v (coverPull l P k u g) z =
    PressureStream.meanPressure d (ell z.2.1 * a) (ell z.2.1 * b) M
      (mul_lt_mul_of_pos_left hab hzl) v (coverPull l P k u f) z)] at ht
  rw [meanPressure_congr_endpoints (hab' := mul_lt_mul_of_pos_left hab hA) hB hC] at ht
  exact ht.trans (congrArg (fun t => (u / l) * t)
    (PhysicalMeanDomain.meanPressure_fiberLocal d (ell' (P z.2.1) * a)
      (ell' (P z.2.1) * b) N (mul_lt_mul_of_pos_left hab hA) w g f (P z.2.1) he
      (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))

theorem streamPotential_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) P k (M N u : ℝ)
    (v w : PressureStream.Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    ell ell' {U} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    streamPotential d a b M ell v (coverPull l P k u f) z =
      (u / l) * streamPotential d a b N ell' w f
        (chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  let C := P.prodMap (TemporalMeanUpdate.coverMap k)
  let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
  have ht := congrFun (streamPotential_pull hl (mul_pos hzl ha)
    (mul_lt_mul_of_pos_left hab hzl) hd C M N u ((0 : S), v) ((0 : T), w) (show M • C ((0 : S), v) = (N * l ^ d) • ((0 : T), w) by
        apply Prod.ext
        · simp [C]
        · exact hshift) (freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ g) (show RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g by
        intro p hne
        have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
        rw [hell] at h
        simp [mul_assoc] at h
        exact h)) z
  rw [(show l * (ell z.2.1 * a) = ell' (P z.2.1) * a by rw [hell]; ring), (show l * (ell z.2.1 * b) = ell' (P z.2.1) * b by rw [hell]; ring)] at ht
  rw [streamPotential_eq_fixed, streamPotential_eq_fixed]
  change PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) (coverPull l P k u g) z = (u / l) *
      PressureStream.streamPotential d (ell' (P z.2.1) * a) (ell' (P z.2.1) * b) N
        ((0 : T), w) g (chartLinear l C z) at ht
  rw [(PhysicalMeanDomain.streamPotential_fiberLocal d _ _ M v
      (coverPull l P k u g) (coverPull l P k u f) z.2.1 (fun _ _ => rfl) z.1 z.2.2 : PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
      ((0 : S), v) (coverPull l P k u g) z =
    PressureStream.streamPotential d (ell z.2.1 * a) (ell z.2.1 * b) M
      ((0 : S), v) (coverPull l P k u f) z)] at ht
  exact ht.trans (congrArg (fun t => (u / l) * t)
    (PhysicalMeanDomain.streamPotential_fiberLocal d (ell' (P z.2.1) * a)
      (ell' (P z.2.1) * b) N w g f (P z.2.1) (fun r Y ↦ (rfl : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y))))
      (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))

end GaugeNaturality

section ProductJets

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem product_jet_bound {U} (hU : IsOpen U) {f g : D → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z} (hz : z ∈ U)
    {m j} (hj : j ≤ m) {A B} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfa : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) z‖ ≤ (2 : ℝ) ^ m * A * B := by
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖ :=
      JetBounds.norm_iteratedFDeriv_mul_le_on hU hf hg hz
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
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

theorem sub_jet_norm_le {U} (hU : IsOpen U) {f g : D → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {z} (hz : z ∈ U) j :
    ‖iteratedFDeriv ℝ j (fun x => f x - g x) z‖ ≤
      ‖iteratedFDeriv ℝ j f z‖ + ‖iteratedFDeriv ℝ j g z‖ := by
  rw [(show (fun x => f x - g x) = f + -g by funext x; exact sub_eq_add_neg _ _), iteratedFDeriv_add_apply (i := j) (x := z) (f := f) (g := -g) ((hf.contDiffAt (hU.mem_nhds hz)).of_le
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ j f z) ((hg.contDiffAt (hU.mem_nhds hz)).of_le
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ j g z).neg,
    iteratedFDeriv_neg_apply]
  simpa [norm_neg] using norm_add_le (iteratedFDeriv ℝ j f z) (-iteratedFDeriv ℝ j g z)

end ProductJets

section LocalQuantitative

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem physicalIntegrals_finiteJets_local {c e d} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) rlo rhi m :
    ∃ K, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (M : ℝ) (v : PressureStream.Plane)
      (f : PressureStream.Lift S → ℝ), ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U) →
      PhysicalMeanDomain.SupportedOn c e U f → ∀ A, 0 ≤ A →
      ∀ z : PressureStream.Lift S, z.2.1 ∈ U → z.1 ∈ Icc rlo rhi →
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (physicalPast d c M ((0 : S), v) f) z‖ ≤ K * A ∧
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), v) f) z‖ ≤ K * A := by
  obtain ⟨K, hK, hb⟩ := physicalIntegrals_finiteJets_fiber (S := S) hc hce hd rlo rhi m
  refine ⟨K, hK, ?_⟩
  intro U hU M v f hf hs A hA z hz hR hin j hj
  obtain ⟨χ, _, hχs, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hf
  have hB := hb M v (PhysicalMeanDomain.localize χ f) hχf (PhysicalMeanDomain.localize_supported hχs hs) A hA z.2.1
    (fun k hk R hR Y => by rw [he.jet_eq k R Y]; exact hin k hk R hR Y) z hR rfl j hj
  rw [((physicalPast_fiberLocal d c M v).germ he).jet_eq j z.1 z.2.2,
    ((physicalTotal_fiberLocal d c M v).germ he).jet_eq j z.1 z.2.2] at hB
  exact hB

omit [FiniteDimensional ℝ S] in
theorem compactPrimitive_supportedGauge {a b d M} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) ell v {U} (hU : IsOpen U)
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (compactPrimitive d a b M ell v f) := by
  intro z hz hn
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  apply RadialPullback.physicalCompact_supported (mul_pos (hl _ hz) ha)
    (mul_lt_mul_of_pos_left hab (hl _ hz)) hd (freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ g) (fun p hp => hs (p.1, (z.2.1, p.2.2)) hz hp : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g) M ((0 : S), v)
  change RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) g z ≠ 0
  change RadialPullback.physicalCompact d (ell z.2.1 * a) (ell z.2.1 * b) M
    ((0 : S), v) f z ≠ 0 at hn
  exact fun hA => hn ((PhysicalMeanDomain.physicalCompact_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
      M v g f z.2.1 (fun _ _ => rfl) z.1 z.2.2).symm.trans hA)

end LocalQuantitative

section ActualChart

open TorusInverse MeanChartCompatibility

/-- The same physical change, in the rank/domain order `(T,Z)`. -/
noncomputable def slowToChartTZ (h : ℝ) (n : ℕ) : Plane →L[ℝ] Plane :=
  (ChartScales.Q n ^ (-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ChartScales.Q n ^ (-CoordinateAlgebra.D h) • ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def physicalToChartTZ (h : ℝ) (n i : ℕ) :
    PressureStream.Lift Plane →L[ℝ] PressureStream.Lift Plane :=
  chartLinear (chartScale n) ((slowToChartTZ h n).prodMap (TemporalMeanUpdate.coverMap i))

end ActualChart


open WeightedRadialPrimitive RadialPullback

section MovingSupport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedFDeriv_supportedGauge_fiber {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → V}
    (hs : ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b))
    {s} (hsU : s ∈ U) j :
    RadialAlias.RadiallySupported (ell s * a) (ell s * b)
      (PhysicalMeanDomain.freezeSlow s (iteratedFDeriv ℝ j f)) := by
  intro p hp
  by_contra hC
  let z : PressureStream.Lift S := (p.1, (s, p.2.2))
  have he : ContinuousAt (fun x => ell x.2.1) z :=
    (hell.continuousAt (hU.mem_nhds hsU)).comp continuous_snd.fst.continuousAt
  have hu : ∀ᶠ x in 𝓝 z, x.2.1 ∈ U :=
    (PhysicalMeanDomain.slowDomain_open hU).mem_nhds hsU
  have hz0 : f =ᶠ[𝓝 z] (fun _ => (0 : V)) := by
    rcases not_and_or.1 hC with hB | hA
    · have hlt : z.1 < ell z.2.1 * a := lt_of_not_ge hB
      filter_upwards [hu, (continuous_fst.continuousAt.eventually_lt (he.mul_const a) hlt)] with x hx hxr
      by_contra hn
      exact (not_le_of_gt hxr) (hs x hx hn).1
    · have hlt : ell z.2.1 * b < z.1 := lt_of_not_ge hA
      filter_upwards [hu, ((he.mul_const b).eventually_lt continuous_fst.continuousAt hlt)] with x hx hxr
      by_contra hn
      exact (not_le_of_gt hxr) (hs x hx hn).2
  exact hp (show iteratedFDeriv ℝ j f z = 0 by
      simpa [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply] using
        (show f =ᶠ[𝓝[univ] z] (fun _ => (0 : V)) by simpa [nhdsWithin_univ] using hz0).iteratedFDerivWithin_eq (𝕜 := ℝ) hz0.self_of_nhds j)

theorem iteratedFDeriv_zero_outsideGauge {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f : PressureStream.Lift S → V}
    (hf : ContDiff ℝ ∞ f)
    (hs : ∀ z, z.2.1 ∈ U → f z ≠ 0 → z.1 ∈ Icc (ell z.2.1 * a) (ell z.2.1 * b))
    {z} (hz : z.2.1 ∈ U)
    (hR : z.1 ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b)) j :
    iteratedFDeriv ℝ j f z = 0 := MeanMomentBounds.supported_zero_outside_open
    (PhysicalMeanDomain.freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous z.2.1)
    (iteratedFDeriv_supportedGauge_fiber hU hell hs hz j) hR

end MovingSupport

section ScaledIntegrals
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_scaled {l} (hl : l ≠ 0) (f : ℝ → V) a b :
    (∫ x in (l * a)..(l * b), f x) = l • ∫ x in a..b, f (l * x) := by aesop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem radialScale_supported {l a b} (hl : 0 < l) {f : ℝ × E → V}
    (hs : RadialAlias.RadiallySupported (l * a) (l * b) f) :
    RadialAlias.RadiallySupported a b (fun z => f (l * z.1, z.2)) := by
  intro z hz
  have h := hs hz
  exact ⟨(mul_le_mul_iff_right₀ hl).1 h.1, (mul_le_mul_iff_right₀ hl).1 h.2⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem radialSlice_scaled {l} (hl : l ≠ 0) M v
    (f : ℝ × E → V) z s :
    radialSlice (M * l) v (fun q => f (l * q.1, q.2)) (z.1 / l, z.2) s =
      radialSlice M v f z (l * s) := by grind [radialSlice]

theorem scaled_transport_past_left_uniform {a b cL cR L}
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) p :
    ∃ K, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → l ≤ L → ∀ (M : ℝ) (v : E) (f : ℝ × E → V),
      Continuous f → RadialAlias.RadiallySupported (l * a) (l * b) f →
      ∀ A, 0 ≤ A →
      (∀ R, R / l ∈ Ioo a b → ∀ Y, ‖f (R, Y)‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z, z.1 / l ∈ Ioo a b → logPosition a (z.1 / l) ≤ logLength a b / 2 →
      ‖TransportPrimitive.pastIntegral M v f z‖ ≤ K * A * logWeight cL cR a b p (z.1 / l) := by
  obtain ⟨K, hK, hb⟩ := transport_past_left_uniform (E := E) (V := V) ha hab hcL hcR p
  refine ⟨L * K, mul_nonneg hL.le hK, ?_⟩
  intro l hl hlL M v f hf hs A hA hin z hz hh
  have hC := radialScale_supported hl hs
  have hB : ∀ R ∈ Ioo a b, ∀ Y,
      ‖f (l * R, Y)‖ ≤ A * logWeight cL cR a b p R := by
    intro R hR Y
    simpa [mul_div_cancel_left₀ _ hl.ne'] using
      hin (l * R) (by simpa [mul_div_cancel_left₀ _ hl.ne'] using hR) Y
  rw [(fun {l a b : ℝ} (hl : 0 < l) M v
      {f : ℝ × E → V} (hf : Continuous f) (hs : RadialAlias.RadiallySupported (l * a) (l * b) f)
      z ↦ show TransportPrimitive.pastIntegral M v f z =
        l • TransportPrimitive.pastIntegral (M * l) v (fun q => f (l * q.1, q.2)) (z.1 / l, z.2) by
      have hc : Continuous (fun q : ℝ × E => f (l * q.1, q.2)) :=
        hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      rw [TransportPrimitive.pastIntegral_eq_radialInterval hf hs,
        TransportPrimitive.pastIntegral_eq_radialInterval (f := fun q => f (l * q.1, q.2))
          hc (radialScale_supported hl hs)]
      change (∫ s in (l * a)..z.1, radialSlice M v f z s) =
        l • ∫ s in a..(z.1 / l), radialSlice (M * l) v (fun q => f (l * q.1, q.2)) (z.1 / l, z.2) s
      simp_rw [radialSlice_scaled hl.ne']
      rw [← integral_scaled hl.ne', mul_div_cancel₀ _ hl.ne']) hl M v hf hs, norm_smul, norm_eq_abs, abs_of_pos hl]
  calc
    _ ≤ l * (K * A * logWeight cL cR a b p (z.1 / l)) := mul_le_mul_of_nonneg_left (hb (M * l) v (fun q => f (l * q.1, q.2)) (hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd) : Continuous (fun q : ℝ × E => f (l * q.1, q.2))) hC A hA hB (z.1 / l, z.2) hz hh) hl.le
    _ ≤ L * (K * A * logWeight cL cR a b p (z.1 / l)) :=
      mul_le_mul_of_nonneg_right hlL (mul_nonneg (mul_nonneg hK hA) (weight_pos cL cR p (logPosition_mem ha hz)).le)
    _ = _ := by ring

theorem scaled_transport_future_right_uniform {a b cL cR L}
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) p :
    ∃ K, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → l ≤ L → ∀ (M : ℝ) (v : E) (f : ℝ × E → V),
      Continuous f → RadialAlias.RadiallySupported (l * a) (l * b) f →
      ∀ A, 0 ≤ A →
      (∀ R, R / l ∈ Ioo a b → ∀ Y, ‖f (R, Y)‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z, z.1 / l ∈ Ioo a b → logLength a b / 2 ≤ logPosition a (z.1 / l) →
      ‖TransportPrimitive.futureIntegral M v f z‖ ≤ K * A * logWeight cL cR a b p (z.1 / l) := by
  obtain ⟨K, hK, hb⟩ := transport_future_right_uniform (E := E) (V := V) ha hab hcL hcR p
  refine ⟨L * K, mul_nonneg hL.le hK, ?_⟩
  intro l hl hlL M v f hf hs A hA hin z hz hh
  rw [(fun {l a b : ℝ} (hl : 0 < l) M v
      {f : ℝ × E → V} (hf : Continuous f) (hs : RadialAlias.RadiallySupported (l * a) (l * b) f)
      z ↦ show TransportPrimitive.futureIntegral M v f z =
        l • TransportPrimitive.futureIntegral (M * l) v (fun q => f (l * q.1, q.2)) (z.1 / l, z.2) by
      rw [TransportPrimitive.futureIntegral_eq_radialInterval hf hs,
        TransportPrimitive.futureIntegral_eq_radialInterval (f := fun q => f (l * q.1, q.2))
          (hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd) : Continuous (fun q : ℝ × E => f (l * q.1, q.2))) (radialScale_supported hl hs)]
      change (∫ s in z.1..(l * b), radialSlice M v f z s) =
        l • ∫ s in (z.1 / l)..b, radialSlice (M * l) v (fun q => f (l * q.1, q.2)) (z.1 / l, z.2) s
      simp_rw [radialSlice_scaled hl.ne']
      rw [← integral_scaled hl.ne', mul_div_cancel₀ _ hl.ne']) hl M v hf hs, norm_smul, norm_eq_abs, abs_of_pos hl]
  calc
    _ ≤ l * (K * A * logWeight cL cR a b p (z.1 / l)) := mul_le_mul_of_nonneg_left (hb (M * l) v (fun q => f (l * q.1, q.2)) (hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd) : Continuous (fun q : ℝ × E => f (l * q.1, q.2))) (radialScale_supported hl hs) A hA (show ∀ R ∈ Ioo a b, ∀ Y,
        ‖f (l * R, Y)‖ ≤ A * logWeight cL cR a b p R by
        intro R hR Y
        simpa [mul_div_cancel_left₀ _ hl.ne'] using
          hin (l * R) (by simpa [mul_div_cancel_left₀ _ hl.ne'] using hR) Y) (z.1 / l, z.2) hz hh) hl.le
    _ ≤ L * (K * A * logWeight cL cR a b p (z.1 / l)) :=
      mul_le_mul_of_nonneg_right hlL (mul_nonneg (mul_nonneg hK hA) (weight_pos cL cR p (logPosition_mem ha hz)).le)
    _ = _ := by ring

end ScaledIntegrals

section ScaledNormalization
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The fixed normalization map has uniform weighted jet bounds when the
weight is read on any admissible dilated radial fiber. -/
theorem normalizeSource_gauge_finiteJets {c e a b d}
    (hc : 0 < c) (hce : c < e) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    cL cR p m :
    ∃ K, 0 ≤ K ∧ ∀ (l : ℝ), 0 < l → c ≤ l * a → l * b ≤ e →
      ∀ (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f → ∀ A, 0 ≤ A → ∀ s,
      (∀ j ≤ m, ∀ R, R / l ∈ Ioo a b → ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A * logWeight cL cR a b p (R / l)) →
      ∀ z : PressureStream.Lift S, z.1 / l ^ d ∈ Ioo (a ^ d) (b ^ d) → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤
          K * A * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (z.1 / l ^ d) := by
  obtain ⟨KC, hKC, hbC⟩ := radial_comp_finiteJets_uniform (E := S × PressureStream.Plane) (V := ℝ)
    (c ^ d) (e ^ d) (inverseChart_contDiff hc d) m
  obtain ⟨KM, hKM, hbM⟩ := radial_multiplier_finiteJets_uniform (E := S × PressureStream.Plane) (V := ℝ)
    (c ^ d) (e ^ d) (sourceMultiplier_contDiff hc hd) m
  let Q := ((min 1 d⁻¹) ^ p)⁻¹
  refine ⟨KM * KC * Q, mul_nonneg (mul_nonneg hKM hKC) ((inv_pos.2 (pow_pos (lt_min zero_lt_one (inv_pos.2 hd)) p)).le : 0 ≤ Q), ?_⟩
  intro l hl hca hbe f hf A hA s hin z hz hzs j hj
  subst s
  have hlp := rpow_pos_of_pos hl d
  have hE : (l * a) ^ d < z.1 := by
    rw [mul_rpow hl.le ha.le]
    linarith [(lt_div_iff₀ hlp).1 hz.1]
  have hF : z.1 < (l * b) ^ d := by
    rw [mul_rpow hl.le (ha.trans hab).le]
    linarith [(div_lt_iff₀ hlp).1 hz.2]
  have hB : z.1 ∈ Ioo (c ^ d) (e ^ d) :=
    ⟨(rpow_le_rpow hc.le hca hd.le).trans_lt hE,
      hF.trans_le (rpow_le_rpow (mul_pos hl (ha.trans hab)).le hbe hd.le)⟩
  have hrp : 0 < inverseChart d c z.1 := hc.trans (inverseChart_mem hc hce hd hB).1
  have hD := inverseChart_rpow hc hd hB.1.le
  have har : l * a < inverseChart d c z.1 :=
    (rpow_lt_rpow_iff (mul_pos hl ha).le hrp.le hd).1 (by simpa [hD] using hE)
  have hrb : inverseChart d c z.1 < l * b :=
    (rpow_lt_rpow_iff hrp.le (mul_pos hl (ha.trans hab)).le hd).1 (by simpa [hD] using hF)
  have hr : inverseChart d c z.1 / l ∈ Ioo a b :=
    ⟨(lt_div_iff₀ hl).2 (by linarith), (div_lt_iff₀ hl).2 (by linarith)⟩
  have hw : 0 ≤ logWeight cL cR a b p (inverseChart d c z.1 / l) :=
    (weight_pos cL cR p (logPosition_mem ha hr)).le
  have hG := hbM (f ∘ liftChart (inverseChart d c))
    (hf.comp (liftChart_contDiff (inverseChart_contDiff hc d))) z ⟨hB.1.le, hB.2.le⟩
    (KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l)))
    (mul_nonneg hKC (mul_nonneg hA hw)) (fun i hi ↦ ((hbC f hf z ⟨hB.1.le, hB.2.le⟩ _ (mul_nonneg hA hw)
        (fun k hk => hin k hk _ hr z.2.2) i hi) : ‖iteratedFDeriv ℝ i (f ∘ liftChart (inverseChart d c)) z‖ ≤
        KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l)))) j hj
  change ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤
    KM * (KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l))) at hG
  have hC := logWeight_power_reverse ha hd hr cL cR p
  rw [(show (inverseChart d c z.1 / l) ^ d = z.1 / l ^ d by rw [div_rpow hrp.le hl.le, hD])] at hC
  calc
    _ ≤ KM * (KC * (A * logWeight cL cR a b p (inverseChart d c z.1 / l))) := hG
    _ ≤ KM * (KC * (A * (Q * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (z.1 / l ^ d)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hC hA) hKC) hKM
    _ = _ := by ring

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem normalizeSource_supportedGauge {c e a b d} (hc : 0 < c) (hce : c < e)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) {ell} {U}
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hs : RadialAlias.RadiallySupported c e f) (hsg : SupportedGauge a b ell U f) :
    SupportedGauge (a ^ d) (b ^ d) (ell · ^ d) U (normalizeSource d c f) := by
  intro z hz hn
  have hA : 0 < z.1 := by
    by_contra h
    exact hn (TransportPrimitive.radial_zero_of_lt (normalizeSource_supported hc hce hd hs)
      ((le_of_not_gt h).trans_lt (rpow_pos_of_pos hc d)))
  have h := hsg (z.1 ^ d⁻¹, z.2) hz (show f (z.1 ^ d⁻¹, z.2) ≠ 0 by
      intro hB
      apply hn
      rw [(normalizeSource_eq_formula hc hce hd hA hs z.2), hB, smul_zero])
  constructor
  · calc
      ell z.2.1 ^ d * a ^ d = (ell z.2.1 * a) ^ d := (mul_rpow (hl _ hz).le ha.le).symm
      _ ≤ (z.1 ^ d⁻¹) ^ d := rpow_le_rpow (mul_pos (hl _ hz) ha).le h.1 hd.le
      _ = z.1 := rpow_inv_rpow hA.le hd.ne'
  · calc
      z.1 = (z.1 ^ d⁻¹) ^ d := (rpow_inv_rpow hA.le hd.ne').symm
      _ ≤ (ell z.2.1 * b) ^ d := rpow_le_rpow (rpow_pos_of_pos hA d⁻¹).le h.2 hd.le
      _ = ell z.2.1 ^ d * b ^ d := mul_rpow (hl _ hz).le (ha.trans hab).le

end ScaledNormalization

section VariableTransport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def normalizedCutoff (a b : ℝ) (ell : S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  TransportPrimitive.interiorCutoff a b (radialRatio ell z)

noncomputable def transportGauge (a b M : ℝ) (ell : S → ℝ) (v : PressureStream.Plane)
    (f : PressureStream.Lift S → ℝ) (z : PressureStream.Lift S) : ℝ :=
  TransportPrimitive.pastIntegral M ((0 : S), v) f z -
    normalizedCutoff a b ell z * TransportPrimitive.totalIntegral M ((0 : S), v) f z

theorem normalizedCutoff_contDiffOn a b {ell} {U : Set S}
    (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (normalizedCutoff a b ell) (PhysicalMeanDomain.slowDomain U) :=
  (TransportPrimitive.interiorCutoff_contDiff a b).comp_contDiffOn (radialRatio_contDiffOn hell hl)

theorem transportGauge_contDiffOn {c e a b M} {ell} {U}
    (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s) v
    {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported c e f) :
    ContDiffOn ℝ ∞ (transportGauge a b M ell v f) (PhysicalMeanDomain.slowDomain U) :=
  (TransportPrimitive.pastIntegral_contDiff hf hs).contDiffOn.sub
    ((normalizedCutoff_contDiffOn a b hell hl).mul
      (TransportPrimitive.totalIntegral_contDiff hf hs).contDiffOn)

/-- No derivative is taken after the scalar change of integration variable.
The estimate uses the original full joint derivatives under the fixed-u integral. -/
theorem transportGauge_finiteJets {c e a b cL cR L} (hce : c < e)
    (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L)
    p m :
    ∃ K, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (ell : S → ℝ), ContDiffOn ℝ ∞ ell U →
      (∀ s ∈ U, 0 < ell s) → (∀ s ∈ U, ell s ≤ L) →
      ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → SupportedGauge a b ell U f →
      ∀ A B, 0 ≤ A → 0 ≤ B → ∀ z, z.2.1 ∈ U →
      z.1 / ell z.2.1 ∈ Ioo a b →
      (∀ j ≤ m, ∀ R, R / ell z.2.1 ∈ Ioo a b → ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b p (R / ell z.2.1)) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (normalizedCutoff a b ell) z‖ ≤ B) → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (transportGauge a b M ell v f) z‖ ≤
        K * (1 + B) * A * logWeight cL cR a b p (z.1 / ell z.2.1) := by
  obtain ⟨ρ, hρ, hρL, hY, hT⟩ := exists_log_plateau_width (b := b) ha
    (c := (2 * a + b) / 3) (d := (a + 2 * b) / 3)
    (by linarith) (by linarith) (by linarith)
    (TransportPrimitive.interiorCutoff a b)
    (fun X hX => TransportPrimitive.interiorCutoff_zero hab hX)
    (fun X hX => TransportPrimitive.interiorCutoff_one hab hX)
  obtain ⟨δ, hδ, hN⟩ := middle_weight_lower_bound
    (L := logLength a b) hcL hcR (half_pos hρ)
  obtain ⟨W, hW, hO⟩ := weight_uniform_bound hcL hcR (logLength a b) p
  choose KL hKL hbL using fun j : Fin (m + 1) =>
    scaled_transport_past_left_uniform (E := S × PressureStream.Plane)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => PressureStream.Lift S) ℝ)
      ha hab hcL hcR hL p
  choose KR hKR hbR using fun j : Fin (m + 1) =>
    scaled_transport_future_right_uniform (E := S × PressureStream.Plane)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => PressureStream.Lift S) ℝ)
      ha hab hcL hcR hL p
  let leftK := ∑ j, KL j
  let rightK := ∑ j, KR j
  let massK := W * (e - c)
  let midK := massK * (1 + (2 : ℝ) ^ m) / δ
  let K := leftK + rightK + midK
  have hLK : 0 ≤ leftK := Finset.sum_nonneg (fun j _ => hKL j)
  have hRK : 0 ≤ rightK := Finset.sum_nonneg (fun j _ => hKR j)
  have hF : 0 ≤ massK := mul_nonneg hW (sub_pos.2 hce).le
  have hZ : 0 ≤ midK := div_nonneg (mul_nonneg hF (by positivity)) hδ.le
  have hH : leftK ≤ K := by dsimp [K]; linarith
  have hKK : 0 ≤ K := hLK.trans hH
  refine ⟨K, hKK, ?_⟩
  intro U hU ell hE hl hu M v f hf hs hsg A B hA hB z hz hR hin hA0 j hj
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hI : ContinuousAt (radialRatio ell) z :=
    (radialRatio_contDiffOn hE hl).continuousOn.continuousAt
      ((PhysicalMeanDomain.slowDomain_open hU).mem_nhds hz)
  have hD : 0 < radialRatio ell z := ha.trans hR.1
  have hQ : ContinuousAt (fun x => logPosition a (radialRatio ell x)) z :=
    (hI.div_const a).log (div_ne_zero hD.ne' ha.ne')
  have hS : ∀ᶠ x in 𝓝 z, 0 < radialRatio ell x := hI.eventually (lt_mem_nhds hD)
  have hG : 0 ≤ logWeight cL cR a b p (z.1 / ell z.2.1) :=
    (weight_pos cL cR p (logPosition_mem ha hR)).le
  have hK : K ≤ K * (1 + B) := by nlinarith
  have hM (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i (TransportPrimitive.pastIntegral M ((0 : S), v) f) z‖ ≤ massK * A ∧
      ‖iteratedFDeriv ℝ i (TransportPrimitive.totalIntegral M ((0 : S), v) f) z‖ ≤ massK * A := by
    have h := transportIntegrals_jet_bound_fiber (M := M) hce.le v hf hs z.2.1 i (fun R _hR Y ↦ show ‖iteratedFDeriv ℝ i f (R, (z.2.1, Y))‖ ≤ A * W by
        by_cases hp : R / ell z.2.1 ∈ Ioo a b
        · exact (hin i hi R hp Y).trans
            (mul_le_mul_of_nonneg_left (hO _ (logPosition_mem ha hp)) hA)
        · have hp' : R ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b) := by
            intro h
            exact hp ⟨(lt_div_iff₀ (hl _ hz)).2 (by linarith [h.1]),
              (div_lt_iff₀ (hl _ hz)).2 (by linarith [h.2])⟩
          rw [iteratedFDeriv_zero_outsideGauge (z := (R, (z.2.1, Y)))
            hU hE.continuousOn hf hsg hz hp' i, norm_zero]
          exact mul_nonneg hA hW) z rfl
    exact ⟨h.1.trans_eq (by dsimp [massK]; ring), h.2.trans_eq (by dsimp [massK]; ring)⟩
  by_cases hV : logPosition a (z.1 / ell z.2.1) ≤ ρ / 2
  · have heq : transportGauge a b M ell v f =ᶠ[𝓝 z]
        TransportPrimitive.pastIntegral M ((0 : S), v) f := by
      filter_upwards [hS, (hQ.eventually (gt_mem_nhds (by change logPosition a (z.1 / ell z.2.1) < ρ; linarith)) : ∀ᶠ x in 𝓝 z, logPosition a (radialRatio ell x) < ρ)] with x hxp hxl
      simp [transportGauge, (show normalizedCutoff a b ell x = 0 by
          have he := hY (logPosition a (radialRatio ell x)) hxl.le
          simp [expCoordinate_logPosition ha hxp] at he
          exact he), zero_mul, sub_zero]
    rw [MeanRankUpdate.iteratedFDeriv_congr_germ heq j,
      TransportPrimitive.iteratedFDeriv_pastIntegral hf hs,
      ← PhysicalMeanDomain.pastIntegral_freeze]
    exact (hbL j' (ell z.2.1) (hl _ hz) (hu _ hz) M ((0 : S), v)
        (PhysicalMeanDomain.freezeSlow z.2.1 (iteratedFDeriv ℝ j f))
        (PhysicalMeanDomain.freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous _)
        (iteratedFDeriv_supportedGauge_fiber hU hE.continuousOn hsg hz j) A hA
        (fun R hR Y => hin j hj R hR Y.2) z hR (by linarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (((Finset.single_le_sum (fun i _ => hKL i) (Finset.mem_univ j') : KL j' ≤ leftK).trans hH).trans hK) hA) hG)
  · by_cases hP : logLength a b - ρ / 2 ≤ logPosition a (z.1 / ell z.2.1)
    · have heq : transportGauge a b M ell v f =ᶠ[𝓝 z]
          -TransportPrimitive.futureIntegral M ((0 : S), v) f := by
        filter_upwards [hS, (hQ.eventually (lt_mem_nhds (by change logLength a b - ρ < logPosition a (z.1 / ell z.2.1); linarith)) : ∀ᶠ x in 𝓝 z, logLength a b - ρ < logPosition a (radialRatio ell x))] with x hxp hxr
        simp [transportGauge, (show normalizedCutoff a b ell x = 1 by
            have he := hT (logPosition a (radialRatio ell x)) hxr.le
            simp [expCoordinate_logPosition ha hxp] at he
            exact he), one_mul, Pi.neg_apply]
        rw [TransportPrimitive.futureIntegral_eq_total_sub_past hf.continuous hs]
        ring
      rw [MeanRankUpdate.iteratedFDeriv_congr_germ heq j, iteratedFDeriv_neg_apply, norm_neg,
        TransportPrimitive.iteratedFDeriv_futureIntegral hf hs,
        ← PhysicalMeanDomain.futureIntegral_freeze]
      exact (hbR j' (ell z.2.1) (hl _ hz) (hu _ hz) M ((0 : S), v)
          (PhysicalMeanDomain.freezeSlow z.2.1 (iteratedFDeriv ℝ j f))
          (PhysicalMeanDomain.freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous _)
          (iteratedFDeriv_supportedGauge_fiber hU hE.continuousOn hsg hz j) A hA
          (fun R hR Y => hin j hj R hR Y.2) z hR (by linarith)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (((Finset.single_le_sum (fun i _ => hKR i) (Finset.mem_univ j') : KR j' ≤ rightK).trans (by dsimp [K]; linarith : rightK ≤ K)).trans hK) hA) hG)
    · have hw : δ ≤ logWeight cL cR a b p (z.1 / ell z.2.1) :=
        hN p (logPosition a (z.1 / ell z.2.1)) ⟨le_of_not_ge hV, le_of_not_ge hP⟩
      have hC := normalizedCutoff_contDiffOn a b hE hl
      have hJ := (TransportPrimitive.totalIntegral_contDiff hf hs (M := M) (v := ((0 : S), v))).contDiffOn (s := PhysicalMeanDomain.slowDomain U)
      exact (((sub_jet_norm_le (PhysicalMeanDomain.slowDomain_open hU) ((TransportPrimitive.pastIntegral_contDiff hf hs (M := M) (v := ((0 : S), v))).contDiffOn (s := PhysicalMeanDomain.slowDomain U)) (hC.mul hJ) hz j).trans
          (add_le_add (hM j hj).1 (product_jet_bound (PhysicalMeanDomain.slowDomain_open hU) hC hJ hz hj hB
              (mul_nonneg hF hA) hA0 (fun i hi => (hM i hi).2))) : ‖iteratedFDeriv ℝ j (transportGauge a b M ell v f) z‖ ≤
          massK * A + (2 : ℝ) ^ m * B * (massK * A)).trans (show massK * A + (2 : ℝ) ^ m * B * (massK * A) ≤ midK * (1 + B) * A * δ by
          dsimp [midK]
          have hA1 : 0 ≤ (2 : ℝ) ^ m := by positivity
          have : 1 + (2 : ℝ) ^ m * B ≤ (1 + (2 : ℝ) ^ m) * (1 + B) := by linarith
          field_simp [hδ.ne']
          linarith [mul_nonneg (mul_nonneg hF hA) (sub_nonneg.2 this)])).trans ((mul_le_mul_of_nonneg_left hw
        (mul_nonneg (mul_nonneg hZ (by positivity)) hA)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)) hA) hG))

end VariableTransport

section LocalComposition
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem radial_comp_finiteJets_local a b {φ}
    (hφ : ContDiff ℝ ∞ φ) m :
    ∃ K, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (F : PressureStream.Lift S → ℝ),
      ContDiffOn ℝ ∞ F (PhysicalMeanDomain.slowDomain U) → ∀ z : PressureStream.Lift S,
      z.2.1 ∈ U → z.1 ∈ Icc a b → ∀ C, 0 ≤ C →
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i F (liftChart φ z)‖ ≤ C) → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (F ∘ liftChart φ) z‖ ≤ K * C := by
  obtain ⟨K, hK, hb⟩ := radial_comp_finiteJets_uniform (E := S × PressureStream.Plane) (V := ℝ) a b hφ m
  refine ⟨K, hK, ?_⟩
  intro U hU F hF z hz hR C hC hin j hj
  obtain ⟨χ, _, _, hχF, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hF
  have h := hb (PhysicalMeanDomain.localize χ F) hχF z hR C hC (fun i hi => by
      change ‖iteratedFDeriv ℝ i (PhysicalMeanDomain.localize χ F) (φ z.1, (z.2.1, z.2.2))‖ ≤ C
      rw [he.jet_eq i (φ z.1) z.2.2]
      exact hin i hi) j hj
  rwa [MeanRankUpdate.iteratedFDeriv_congr_germ ((he.eventuallyEq (φ z.1) z.2.2).comp_tendsto (liftChart_contDiff hφ).continuous.continuousAt : (PhysicalMeanDomain.localize χ F ∘ liftChart φ) =ᶠ[𝓝 z] (F ∘ liftChart φ)) j] at h

end LocalComposition

section PhysicalTransportIdentity
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem cutoff_eq_normalizedCutoff {c a b d} (hc : 0 < c) (ha : 0 < a)
    ell (z : PressureStream.Lift S) (hl : 0 < ell z.2.1)
    (hleft : c ≤ ell z.2.1 * a) (hR : z.1 / ell z.2.1 ∈ Ioo a b) :
    cutoff d a b ell z = normalizedCutoff (a ^ d) (b ^ d) (ell · ^ d)
      (liftChart (powerChart d c) z) := by
  have hr : c < z.1 := hleft.trans_lt (by linarith [(lt_div_iff₀ hl).1 hR.1])
  have hA : 0 < z.1 / ell z.2.1 := ha.trans hR.1
  simp [cutoff, radialRatio, physicalCutoff, normalizedCutoff, liftChart]
  rw [powerChart_eq ha (by linarith [hR.1]) d, powerChart_eq hc (by linarith) d,
    div_rpow (hc.trans hr).le hl.le]

theorem compactPrimitive_eq_transportGauge {c a b d M}
    (hc : 0 < c) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    ell v {U} (hU : IsOpen U)
    (hl : ∀ s ∈ U, 0 < ell s) (hleft : ∀ s ∈ U, c ≤ ell s * a)
    {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    (z : PressureStream.Lift S) (hz : z.2.1 ∈ U) (hR : z.1 / ell z.2.1 ∈ Ioo a b) :
    compactPrimitive d a b M ell v f z =
      transportGauge (a ^ d) (b ^ d) M (ell · ^ d) v (normalizeSource d c f)
        (liftChart (powerChart d c) z) := by
  rw [compactPrimitive_reference hc ha hab hd ell v hU hl hleft hf hs z hz,
    cutoff_eq_normalizedCutoff hc ha ell z (hl _ hz) (hleft _ hz) hR]
  rfl

theorem compactPrimitive_transportGauge_germ {c a b d M}
    (hc : 0 < c) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    ell v {U} (hU : IsOpen U)
    (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s)
    (hleft : ∀ s ∈ U, c ≤ ell s * a) {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    (z : PressureStream.Lift S) (hz : z.2.1 ∈ U) (hR : z.1 / ell z.2.1 ∈ Ioo a b) :
    compactPrimitive d a b M ell v f =ᶠ[𝓝 z]
      (transportGauge (a ^ d) (b ^ d) M (ell · ^ d) v (normalizeSource d c f) ∘
        liftChart (powerChart d c)) := by
  filter_upwards [((radialRatio_contDiffOn hell hl).continuousOn.isOpen_inter_preimage
      (PhysicalMeanDomain.slowDomain_open hU) isOpen_Ioo : IsOpen (PhysicalMeanDomain.slowDomain U ∩ radialRatio ell ⁻¹' Ioo a b)).mem_nhds ⟨hz, hR⟩] with p hp
  exact compactPrimitive_eq_transportGauge hc ha hab hd ell v hU hl hleft hf hs p hp.1 hp.2

end PhysicalTransportIdentity

section QWeighted
open LocalSignedRequest

/-- A fixed containing shell is used only to normalize the integral.  The
weight and the actual cutoff continue to use the moving profile endpoints. -/
theorem qLength_reference_bounds {coord a b} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) :
    ∃ c e L, 0 < c ∧ c < e ∧ 0 < L ∧
      (∀ s ∈ U.carrier, 0 < qLength coord s) ∧
      (∀ s ∈ U.carrier, c ≤ qLength coord s * a) ∧
      (∀ s ∈ U.carrier, qLength coord s * b ≤ e) ∧
      (∀ s ∈ U.carrier, qLength coord s ≤ L) := by
  let l := sqrt U.qlo
  let L := sqrt (|U.qhi| + U.qlo + 1)
  have hl : 0 < l := sqrt_pos.2 U.qlo_pos
  have hL : 0 < L := sqrt_pos.2 (by have := abs_nonneg U.qhi; linarith [U.qlo_pos])
  have hA : ∀ s ∈ U.carrier, l ≤ qLength coord s :=
    fun s hs => sqrt_le_sqrt (U.q_mem s hs).1
  have hB : ∀ s ∈ U.carrier, qLength coord s ≤ L := by
    intro s hs
    apply sqrt_le_sqrt
    exact (U.q_mem s hs).2.trans (by have := le_abs_self U.qhi; linarith [U.qlo_pos])
  refine ⟨l * a / 2, L * b + 1, L, by positivity, ?_, hL,
    fun s hs => hl.trans_le (hA s hs), ?_, ?_, hB⟩
  · have h1 : l * a ≤ L * a := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by have := abs_nonneg U.qhi; linarith) : l ≤ L) ha.le
    have h2 : L * a < L * b := mul_lt_mul_of_pos_left hab hL
    have hp : 0 < l * a := mul_pos hl ha
    linarith
  · intro s hs
    have hh := mul_le_mul_of_nonneg_right (hA s hs) ha.le
    have hp : 0 < l * a := mul_pos hl ha
    linarith
  · intro s hs
    have hh := mul_le_mul_of_nonneg_right (hB s hs) (ha.trans hab).le
    linarith

noncomputable def normalizedCutoffModel (d a b : ℝ) (y : MeanRankUpdate.ModelPoint) : ℝ :=
  TransportPrimitive.interiorCutoff (a ^ d) (b ^ d) (y.2.1 / (sqrt y.1) ^ d)

theorem normalizedCutoff_q_finiteJets {coord qlo qhi rlo rhi}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) (d a b : ℝ)
    {V : Set MeanRankUpdate.ChartPoint}
    (hT : ∀ z ∈ V, MeanRankUpdate.chartInput z ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ z ∈ V, MeanRankUpdate.chartQ coord z ∈ Icc qlo qhi)
    (hR : ∀ z ∈ V, z.1 ∈ Icc rlo rhi) m :
    ∃ B, 0 ≤ B ∧ JetBounds.FiniteJetBound m
      (normalizedCutoff (a ^ d) (b ^ d) (qLength coord · ^ d)) V B := by
  rw [(fun (coord d a b : ℝ) ↦ (rfl : normalizedCutoff (a ^ d) (b ^ d) (qLength coord · ^ d) =
        MeanRankUpdate.chartKernel coord (normalizedCutoffModel d a b)))]
  exact MeanRankUpdate.chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR
    ((show ContDiffOn ℝ ∞ (normalizedCutoffModel d a b) PhysicalCoordinateBounds.positiveTime by
        intro y hy
        have hp : 0 < sqrt y.1 := sqrt_pos.2 hy
        exact ((TransportPrimitive.interiorCutoff_contDiff (a ^ d) (b ^ d)).contDiffAt.comp y
          (contDiffAt_snd.fst.div
            ((contDiffAt_fst.sqrt (ne_of_gt hy)).rpow_const_of_ne hp.ne')
            (rpow_pos_of_pos hp d).ne')).contDiffWithinAt)) m

/-- Uniform finite seminorm inequality for the actual q-gauge primitive.
The constant precedes all frequencies, sources, amplitudes and evaluation points. -/
theorem compactPrimitive_q_finiteJets_global {coord a b c e d cL cR L}
    (U : SlowRegion coord) (hc : 0 < c) (hce : c < e) (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L)
    (hl : ∀ s ∈ U.carrier, 0 < qLength coord s)
    (hleft : ∀ s ∈ U.carrier, c ≤ qLength coord s * a)
    (hright : ∀ s ∈ U.carrier, qLength coord s * b ≤ e)
    (hupp : ∀ s ∈ U.carrier, qLength coord s ≤ L) p m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift PressureStream.Plane → ℝ),
      ContDiff ℝ ∞ f → RadialAlias.RadiallySupported c e f → SupportedGauge a b (qLength coord) U.carrier f →
      ∀ A, 0 ≤ A → ∀ z : PressureStream.Lift PressureStream.Plane,
      z.2.1 ∈ U.carrier → z.1 / qLength coord z.2.1 ∈ Ioo a b →
      (∀ j ≤ m, ∀ R, R / qLength coord z.2.1 ∈ Ioo a b → ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b p (R / qLength coord z.2.1)) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (compactPrimitive d a b M (qLength coord) v f) z‖ ≤
        K * A * logWeight cL cR a b p (z.1 / qLength coord z.2.1) := by
  have hcU : 0 < c ^ d := rpow_pos_of_pos hc d
  have haU : 0 < a ^ d := rpow_pos_of_pos ha d
  have hH : ContDiffOn ℝ ∞ (qLength coord) U.carrier :=
    (qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)
  have hD : ContDiffOn ℝ ∞ (qLength coord · ^ d) U.carrier :=
    hH.rpow_const_of_ne (fun s hs => (hl s hs).ne')
  let V : Set MeanRankUpdate.ChartPoint := {z | z.2.1 ∈ U.carrier ∧ z.1 ∈ Icc (c ^ d) (e ^ d)}
  obtain ⟨B, hB, hbB⟩ := normalizedCutoff_q_finiteJets U.coord_pos U.coord_lt_one U.qlo_pos d a b
    (V := V) (fun z hz => U.time_pos z.2.1 hz.1) (fun z hz => U.q_mem z.2.1 hz.1) (fun _ hz => hz.2) m
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_gauge_finiteJets (S := PressureStream.Plane) hc hce ha hab hd cL cR p m
  obtain ⟨KT, hKT, hbT⟩ := transportGauge_finiteJets (S := PressureStream.Plane) (rpow_lt_rpow hc.le hce hd : c ^ d < e ^ d) haU (rpow_lt_rpow ha.le hab hd : a ^ d < b ^ d) (mul_pos (sq_pos_of_pos hd) hcL : 0 < d ^ 2 * cL) (mul_pos (sq_pos_of_pos hd) hcR : 0 < d ^ 2 * cR) (rpow_pos_of_pos hL d : 0 < L ^ d) p m
  obtain ⟨KP, hKP, hbP⟩ := radial_comp_finiteJets_local (S := PressureStream.Plane) c e (powerChart_contDiff hc d) m
  let Q := ((min 1 d) ^ p)⁻¹
  have hQ : 0 ≤ Q := (inv_pos.2 (pow_pos (lt_min zero_lt_one hd) p)).le
  refine ⟨KP * KT * (1 + B) * KN * Q, by positivity, ?_⟩
  intro M v f hf hs hsg A hA z hz hR hin j hj
  have hC : c < z.1 := (hleft _ hz).trans_lt (by linarith [(lt_div_iff₀ (hl _ hz)).1 hR.1])
  have hE : z.1 < e := (show z.1 < qLength coord z.2.1 * b by
      linarith [(div_lt_iff₀ (hl _ hz)).1 hR.2]).trans_le (hright _ hz)
  have hF : powerChart d c z.1 = z.1 ^ d := powerChart_eq hc (by linarith) d
  let zU := liftChart (powerChart d c) z
  have hzU : zU.1 ∈ Icc (c ^ d) (e ^ d) := by
    change powerChart d c z.1 ∈ Icc (c ^ d) (e ^ d)
    rw [hF]
    exact ⟨rpow_le_rpow hc.le hC.le hd.le,
      rpow_le_rpow (hc.trans hC).le hE.le hd.le⟩
  have hI : zU.1 / qLength coord z.2.1 ^ d = (z.1 / qLength coord z.2.1) ^ d := by
    change powerChart d c z.1 / qLength coord z.2.1 ^ d = _
    rw [hF, div_rpow (hc.trans hC).le (hl _ hz).le]
  have hG : zU.1 / qLength coord z.2.1 ^ d ∈ Ioo (a ^ d) (b ^ d) := by grind [rpow_lt_rpow]
  let g := normalizeSource d c f
  have hg : ContDiff ℝ ∞ g := normalizeSource_contDiff hc hd hf
  have hgs : RadialAlias.RadiallySupported (c ^ d) (e ^ d) g := normalizeSource_supported hc hce hd hs
  rw [MeanRankUpdate.iteratedFDeriv_congr_germ (compactPrimitive_transportGauge_germ (M := M) hc ha hab hd (qLength coord) v U.isOpen
      hH hl hleft hf.contDiffOn hsg z hz hR) j]
  have hw := logWeight_power_forward ha hd hR cL cR p
  rw [← hI] at hw
  calc
    _ ≤ KP * (KT * (1 + B) * (KN * A) *
        logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (zU.1 / qLength coord z.2.1 ^ d)) := (hbP U.carrier U.isOpen _ (transportGauge_contDiffOn (a := a ^ d) (b := b ^ d) (M := M) hD (fun s hs => rpow_pos_of_pos (hl s hs) d) v hg hgs) z hz ⟨hC.le, hE.le⟩ _ (mul_nonneg (by positivity) (weight_pos _ _ p (logPosition_mem haU hG)).le : 0 ≤ KT * (1 + B) * (KN * A) *
            logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (zU.1 / qLength coord z.2.1 ^ d)) (fun i hi ↦ show ‖iteratedFDeriv ℝ i (transportGauge (a ^ d) (b ^ d) M (qLength coord · ^ d) v g) zU‖ ≤
              KT * (1 + B) * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p
                (zU.1 / qLength coord z.2.1 ^ d) by
            exact hbT U.carrier U.isOpen _ hD (fun s hs => rpow_pos_of_pos (hl s hs) d)
              (fun s hs => rpow_le_rpow (hl s hs).le (hupp s hs) hd.le)
              M v g hg hgs (normalizeSource_supportedGauge hc hce ha hab hd hl hs hsg) (KN * A) B (mul_nonneg hKN hA) hB zU hz hG
              (fun k hk R hR Y => hbN (qLength coord z.2.1) (hl _ hz) (hleft _ hz) (hright _ hz)
                f hf A hA z.2.1 hin (R, (z.2.1, Y)) hR rfl k hk)
              (fun k hk => hbB k hk zU ⟨hz, hzU⟩) i hi) j hj)
    _ = (KP * (KT * (1 + B) * (KN * A))) *
        logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (zU.1 / qLength coord z.2.1 ^ d) := by ring
    _ ≤ (KP * (KT * (1 + B) * (KN * A))) *
        (Q * logWeight cL cR a b p (z.1 / qLength coord z.2.1)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

end QWeighted

section LocalWeighted
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem localize_supportedGauge {a b} {ell} {U}
    {f} (hs : SupportedGauge a b ell U f) (χ : S → ℝ) :
    SupportedGauge a b ell U (PhysicalMeanDomain.localize χ f) := by
  intro z hz hn
  apply hs z hz
  intro hA
  exact hn (by simp [PhysicalMeanDomain.localize, hA, smul_zero])

variable [FiniteDimensional ℝ S]

theorem iteratedFDeriv_zero_outsideGauge_on {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f)
    {z : PressureStream.Lift S} (hz : z.2.1 ∈ U)
    (hR : z.1 ∉ Ioo (ell z.2.1 * a) (ell z.2.1 * b)) j :
    iteratedFDeriv ℝ j f z = 0 := by
  obtain ⟨χ, _, _, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hf
  rw [← he.jet_eq j z.1 z.2.2]
  exact iteratedFDeriv_zero_outsideGauge hU hell hχf (localize_supportedGauge hs χ) hz hR j

end LocalWeighted

section MovingClasses
open LocalSignedRequest WeightedClasses

variable {coord a b d cL cR : ℝ} (U : SlowRegion coord)

theorem compactPrimitive_q_contDiffOn (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (compactPrimitive d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, L, hc, hce, _, hl, hB, hA, _⟩ := qLength_reference_bounds U ha hab
  exact compactPrimitive_contDiffOn hc hce ha hab hd v U.isOpen
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs))
    hl hB hA hf hs

theorem compactPrimitive_q_finiteJets (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hcL : 0 < cL) (hcR : 0 < cR) p m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (f : Point → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier) →
      SupportedGauge a b (qLength coord) U.carrier f → ∀ A, 0 ≤ A →
      ∀ z : Point, z.2.1 ∈ U.carrier → z.1 / qLength coord z.2.1 ∈ Ioo a b →
      (∀ j ≤ m, ∀ R, R / qLength coord z.2.1 ∈ Ioo a b → ∀ Y,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b p (R / qLength coord z.2.1)) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (compactPrimitive d a b M (qLength coord) v f) z‖ ≤
        K * A * logWeight cL cR a b p (z.1 / qLength coord z.2.1) := by
  obtain ⟨c, e, L, hc, hce, hL, hl, hC, hB, hD⟩ := qLength_reference_bounds U ha hab
  obtain ⟨K, hK, hb⟩ := compactPrimitive_q_finiteJets_global U hc hce ha hab hd hcL hcR hL
    hl hC hB hD p m
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA z hz hR hin j hj
  obtain ⟨χ, _, hχs, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization U.isOpen hz hf
  have h := hb M v (PhysicalMeanDomain.localize χ f) hχf
    (PhysicalMeanDomain.localize_supported hχs (fun x hx hn => ⟨(hC _ hx).trans (hs x hx hn).1, (hs x hx hn).2.trans (hB _ hx)⟩ : PhysicalMeanDomain.SupportedOn c e U.carrier f)) (localize_supportedGauge hs χ)
    A hA z hz hR (fun i hi R hR Y => by rw [he.jet_eq i R Y]; exact hin i hi R hR Y) j hj
  rwa [((compactPrimitive_fiberLocal d a b M (qLength coord) v).germ he).jet_eq j z.1 z.2.2] at h

variable (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

theorem meanClass_compactPrimitive (hab : a < b) (hd : 0 < d)
    {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => compactPrimitive d a b (M n) (qLength coord) (v n) (f n)) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  refine ⟨fun _ z hz => st.zeta_nonneg z hz,
    fun n => (compactPrimitive_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n)).mono (fun x hx =>
        ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx).1 : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hclass.bounds m
  obtain ⟨K, hK, hA⟩ := compactPrimitive_q_finiteJets U ha hab hd hcL hcR p m
  refine ⟨K * C, mul_nonneg hK hC, p, ?_⟩
  intro n z hz j hj
  have hzm := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz
  rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α (K * C) p n z hzm.2]
  exact (hA (M n) (v n) (f n) (hf n) (hs n) _ (mul_nonneg (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le) (pow_nonneg (zero_le_one.trans (hL n)) p) : 0 ≤ C * ε n ^ α * L n ^ p) z hzm.1 hzm.2 (fun i hi R hR
      Y ↦ show ‖iteratedFDeriv ℝ i (f n) (R, (z.2.1, Y))‖ ≤
        (C * ε n ^ α * L n ^ p) * logWeight cL cR a b p (R / qLength coord z.2.1) by
      have h := hb n (R, (z.2.1, Y)) ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL _).2 ⟨hzm.1, hR⟩ : (R, (z.2.1, Y)) ∈ st.domain) i hi
      rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α C p n (R, (z.2.1, Y)) hR] at h
      exact h) j hj).trans_eq (by
    change K * (C * ε n ^ α * L n ^ p) * logWeight cL cR a b p (z.1 / qLength coord z.2.1) =
      (K * C * ε n ^ α * L n ^ p) * logWeight cL cR a b p (z.1 / qLength coord z.2.1)
    ring)

theorem meanClass_moving_localBandJets {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L α f := by
  intro m
  obtain ⟨C, hC, p, hb⟩ := hclass.bounds m
  obtain ⟨W, hW, hA⟩ := weight_uniform_bound hcL hcR (logLength a b) p
  refine ⟨C * W, mul_nonneg hC hW, p, ?_⟩
  intro n z hz j hj
  have hp : 0 < qLength coord z.2.1 := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hz)
  by_cases hR : z.1 / qLength coord z.2.1 ∈ Ioo a b
  · have hB := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).2 ⟨hz, hR⟩
    have h := hb n z hB j hj
    rw [movingStrip_majorant_eq U a b cL cR ha hcL hcR ε L hε hεone hL α C p n z hR] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hA _ (logPosition_mem ha hR)) (mul_nonneg (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le)
        (pow_nonneg (zero_le_one.trans (hL n)) p) : 0 ≤ C * ε n ^ α * L n ^ p))).trans_eq (by ring)
  · have hR' : z.1 ∉ Ioo (qLength coord z.2.1 * a) (qLength coord z.2.1 * b) := by
      intro h
      exact hR ⟨(lt_div_iff₀ hp).2 (by linarith [h.1]), (div_lt_iff₀ hp).2 (by linarith [h.2])⟩
    rw [iteratedFDeriv_zero_outsideGauge_on U.isOpen (((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)).continuousOn : ContinuousOn (qLength coord) U.carrier) (hf n) (hs n) hz hR' j, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC hW) (rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) p)

theorem localBandJets_unweighted_moving {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hB : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx =>
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx).1
  refine ⟨fun _ _ _ => zero_le_one, fun n => (hf n).mono hB, ?_⟩
  intro m
  obtain ⟨C, hC, k, hA⟩ := hb m
  refine ⟨C, hC, k, ?_⟩
  intro n z hz j hj
  apply (hA n z (hB hz) j hj).trans
  change C * ε n ^ α * L n ^ k ≤ C * ε n ^ α * st.growth n z ^ k * 1
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (hL n)) (st.slow_le_growth n z) k)
    (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le)

theorem meanClass_pressureMass_moving (hab : a < b) {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => MeanMomentBounds.liftedPressureMass (f n)) := by
  obtain ⟨c, e, R, hc, hce, hR, hl, hC, hB, hD⟩ := qLength_reference_bounds U ha hab
  have hA (n : ℕ) : PhysicalMeanDomain.SupportedOn c e U.carrier (f n) := fun x hx hn =>
    ⟨(hC _ hx).trans (hs n x hx hn).1, (hs n x hx hn).2.trans (hB _ hx)⟩
  exact localBandJets_unweighted_moving U ha hcL hcR ε L hε hεone hL
    (fun n => PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen (hf n) (hA n))
    (PhysicalMeanDomain.LocalBandJets.liftedPressureMass hce.le U.isOpen
      (meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass) hf hA)

theorem chartKernel_unweighted_moving (g : MeanRankUpdate.ModelPoint → ℝ)
    (hg : ContDiffOn ℝ ∞ g PhysicalCoordinateBounds.positiveTime) :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ => MeanRankUpdate.chartKernel coord g) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have hA : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx =>
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx).1
  have ht : ∀ z ∈ st.domain, MeanRankUpdate.chartInput z ∈ PhysicalCoordinateBounds.positiveTime :=
    fun z hz => U.time_pos z.2.1 (hA hz)
  apply unweighted_of_finiteJetBounds st _ (MeanRankUpdate.chartKernel_contDiffOn U.coord_pos U.coord_lt_one ht hg)
  intro m
  obtain ⟨C, _, hb⟩ := MeanRankUpdate.chartKernel_finiteJetBounds U.coord_pos U.coord_lt_one U.qlo_pos
    ht (fun z hz => U.q_mem z.2.1 (hA hz))
    (fun z hz => moving_radial_bounds U ha (hA hz)
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).2) hg m
  exact ⟨C, hb⟩

theorem inverseLength_unweighted_moving :
    UnweightedClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ z => (qLength coord z.2.1)⁻¹) := by
  apply chartKernel_unweighted_moving U ha hcL hcR ε L hε hεone hL (fun y => (sqrt y.1)⁻¹)
  intro y hy
  exact ((contDiffAt_fst.sqrt (ne_of_gt hy)).inv (sqrt_pos.2 hy).ne').contDiffWithinAt

theorem density_meanClass_moving hab :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) 0
      (fun _ => density a b hab (qLength coord)) := by
  have he := MeanIncrementBounds.Class.coefficient_mul (inverseLength_unweighted_moving (b := b) U ha hcL hcR ε L hε hεone hL) (meanClass_profileMap U a b cL cR ha hcL hcR ε L hε hεone hL
      (PhysicalMeanDomain.memClass_restrict ha hcL hcR ε L hε hεone hL U.carrier U.isOpen
        (MeanIncrementBounds.rho_meanClass (P := PressureStream.Plane × PressureStream.Plane)
          ha hab hcL hcR ε L hε hεone hL)))
  simp [zero_add] at he
  exact he

include ha in
theorem pressureSource_q_contDiffOn hab {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (pressureSource a b hab (qLength coord) f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, R, hc, hce, hR, hl, hB, hA, hC⟩ := qLength_reference_bounds U ha hab
  exact hf.sub ((density_contDiffOn hab
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)) hl).mul
    (PhysicalMeanDomain.liftedPressureMass_contDiffOn U.isOpen hf (fun x hx hn =>
        ⟨(hB _ hx).trans (hs x hx hn).1, (hs x hx hn).2.trans (hA _ hx)⟩ : PhysicalMeanDomain.SupportedOn c e U.carrier f)))

include ha in
theorem meanPressure_q_contDiffOn hab (hd : 0 < d) M v
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (meanPressure d a b M hab (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) :=
  compactPrimitive_q_contDiffOn U ha hab hd M v (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) hs)

include ha in
theorem meanPressure_q_supportedGauge hab (hd : 0 < d) M v
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    SupportedGauge a b (qLength coord) U.carrier (meanPressure d a b M hab (qLength coord) v f) :=
  compactPrimitive_supportedGauge ha hab hd (qLength coord) v U.isOpen
    (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs))
    (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) hs)

theorem meanClass_pressureSource hab {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => pressureSource a b hab (qLength coord) (f n)) := by
  have hA := MeanIncrementBounds.Class.mul_coefficient (density_meanClass_moving U ha hcL hcR ε L hε hεone hL hab) (meanClass_pressureMass_moving U ha hcL hcR ε L hε hεone hL hab hf hs hclass)
  simp [zero_add] at hA
  exact MeanIncrementBounds.Class.sub hclass hA

theorem meanClass_meanPressure hab (hd : 0 < d) {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => meanPressure d a b (M n) hab (qLength coord) (v n) (f n)) := meanClass_compactPrimitive U ha hcL hcR ε L hε hεone hL hab hd
    (fun n => pressureSource_q_contDiffOn U ha hab (hf n) (hs n))
    (fun n => pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) (hs n))
    (meanClass_pressureSource U ha hcL hcR ε L hε hεone hL hab hf hs hclass) M v

end MovingClasses

section Periodicity
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem compactPrimitive_periodicOn d a b M ell v
    {U} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (compactPrimitive d a b M ell v f) := by
  intro R s hs Y k
  simp [compactPrimitive, physicalCompact, pullback, liftChart, comp_def,
    TransportPrimitive.compactIntegral, TransportPrimitive.pastIntegral, TransportPrimitive.totalIntegral, (show (fun q => normalizeSource d (ell s * a) f
      (TransportPrimitive.shift M ((0 : S), v)
        (powerChart d (ell s * a) R, (s, Y + ((k.1 : ℝ), (k.2 : ℝ)))) q)) =
      fun q => normalizeSource d (ell s * a) f
      (TransportPrimitive.shift M ((0 : S), v)
        (powerChart d (ell s * a) R, (s, Y)) q) by
        funext q
        simp [normalizeSource, liftChart, TransportPrimitive.shift,
          Prod.add_def, Prod.smul_def, smul_zero, add_zero]
        simpa [Prod.add_def, Prod.smul_def, add_right_comm] using
          congrArg (fun u => sourceMultiplier d (ell s * a)
            (powerChart d (ell s * a) R + q) • u)
            (hp (inverseChart d (ell s * a) (powerChart d (ell s * a) R + q)) s hs
              (Y + (M * q) • v) k))]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_periodicOn {a b} hab ell
    {U} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (pressureSource a b hab ell f) := by
  intro r s hs Y k
  dsimp [pressureSource, density, radialRatio]
  exact congrArg (fun x => x - (ell s)⁻¹ * PressureStream.rho a b hab (r / ell s) *
    PressureStream.pressureMass f s) (hp r s hs Y k)

theorem meanPressure_periodicOn {a b} hab d M ell
    v {U} {f : PressureStream.Lift S → ℝ}
    (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (meanPressure d a b M hab ell v f) :=
  compactPrimitive_periodicOn d a b M ell v (pressureSource_periodicOn hab ell hp)

theorem streamPotential_periodicOn d a b M ell v
    {U} {f : PressureStream.Lift S → ℝ} (hp : PhysicalMeanDomain.PeriodicOn U f) :
    PhysicalMeanDomain.PeriodicOn U (streamPotential d a b M ell v f) := by
  intro r s hs Y k
  exact congrArg (fun x => x / r) (compactPrimitive_periodicOn d a b M ell v (show PhysicalMeanDomain.PeriodicOn U (PressureStream.weightedSource f) by
      intro r s hs Y k
      dsimp [PressureStream.weightedSource]
      exact congrArg (fun x => r * x) (hp r s hs Y k)) r s hs Y k)

end Periodicity

section MovingSupportClass
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

theorem localBandJets_meanClass_of_gaugeInteriorSupport {c e α}
    (hac : a < c) (heb : e < b) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge c e (qLength coord) U.carrier (f n))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  let sb := logStripData (E := PressureStream.Plane × PressureStream.Plane)
    a b cL cR ha hcL hcR ε L hε hεone hL
  have hF (r : ℝ) (hr : r ∈ Icc c e) : (r, (0 : PressureStream.Plane × PressureStream.Plane)) ∈ sb.domain :=
    ⟨hac.trans_le hr.1, hr.2.trans_lt heb⟩
  obtain ⟨δ, hδ, hA⟩ := IsCompact.exists_forall_le' isCompact_Icc (sb.zeta_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hF : ContinuousOn (fun r => sb.zeta (r, 0)) (Icc c e)) (fun r hr ↦ (zeta_pos cL cR (logPosition_mem ha (hF r hr)) : 0 < sb.zeta (r, 0)))
  have hE : st.domain ⊆ PhysicalMeanDomain.slowDomain U.carrier := fun x hx =>
    ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL x).1 hx).1
  refine ⟨fun _ z hz => st.zeta_nonneg z hz, fun n => (hf n).mono hE, ?_⟩
  intro m
  obtain ⟨C, hC, k, hD⟩ := hb m
  refine ⟨C / δ, div_nonneg hC hδ.le, k, ?_⟩
  intro n z hz j hj
  have hzs := hE hz
  have hB : 0 < qLength coord z.2.1 := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hzs)
  by_cases hpi : z.1 / qLength coord z.2.1 ∈ Icc c e
  · have hζ : δ ≤ st.zeta z := hA (z.1 / qLength coord z.2.1) hpi
    calc
      _ ≤ C * ε n ^ α * L n ^ k := hD n z hzs j hj
      _ ≤ C * ε n ^ α * st.growth n z ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hL n)) (st.slow_le_growth n z) k : L n ^ k ≤ st.growth n z ^ k) (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le)
      _ = (C / δ * ε n ^ α * st.growth n z ^ k) * δ := by field_simp
      _ ≤ (C / δ * ε n ^ α * st.growth n z ^ k) * st.zeta z := mul_le_mul_of_nonneg_left hζ (mul_nonneg (mul_nonneg (div_nonneg hC hδ.le) (rpow_pos_of_pos (hε n) α).le)
          (pow_nonneg (st.growth_nonneg n z) _) : 0 ≤ C / δ * ε n ^ α * st.growth n z ^ k)
      _ = _ := rfl
  · have hr : z.1 ∉ Ioo (qLength coord z.2.1 * c) (qLength coord z.2.1 * e) := by
      intro h
      exact hpi ⟨((lt_div_iff₀ hB).2 (by linarith [h.1])).le,
        ((div_lt_iff₀ hB).2 (by linarith [h.2])).le⟩
    rw [iteratedFDeriv_zero_outsideGauge_on U.isOpen
      ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)).continuousOn
      (hf n) (hs n) hzs hr j, norm_zero]
    exact majorant_nonneg st _ α (div_nonneg hC hδ.le) k n z (st.zeta_nonneg z hz)

theorem meanClass_radialMultiply_moving {φ} (hφ : ContDiff ℝ ∞ φ)
    {α} {f : ℕ → Point → ℝ}
    (hf : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n z => φ z.1 * f n z) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  have he := MeanIncrementBounds.Class.coefficient_mul (show UnweightedClass st 0 (fun _ z => φ z.1) by
      apply unweighted_of_finiteJetBounds st _ (hφ.comp contDiff_fst).contDiffOn
      intro m
      obtain ⟨C, _, hA⟩ := cutoff_finiteJet_bound (E := PressureStream.Plane × PressureStream.Plane)
        (sqrt U.qlo * a) (sqrt U.qhi * b) φ hφ m
      exact ⟨C, fun j hj z hz => hA j hj z ((fun z hz ↦ (moving_radial_bounds U ha
          ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).1
          ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).2 : z.1 ∈ Icc (sqrt U.qlo * a) (sqrt U.qhi * b))) z hz)⟩) hf
  simp [zero_add] at he
  exact he

theorem meanClass_divideRadius_moving {α} {f}
    (hf : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => PressureStream.divideRadius (f n)) := by
  let c := sqrt U.qlo * a / 4
  have hc : 0 < c := by dsimp [c]; exact div_pos (mul_pos (sqrt_pos.2 U.qlo_pos) ha) (by norm_num)
  let φ := fun r => (positiveRadius c r)⁻¹
  apply MeanRankUpdate.meanClass_congr_on (meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL ((positiveRadius_contDiff c).inv (fun r => (positiveRadius_pos hc r).ne') : ContDiff ℝ ∞ φ) hf)
  intro n z hz
  change f n z / z.1 = (positiveRadius c z.1)⁻¹ * f n z
  rw [positiveRadius_eq_self hc (show 2 * c ≤ z.1 by
      dsimp [c]; have := mul_pos (sqrt_pos.2 U.qlo_pos) ha; linarith [(moving_radial_bounds U ha
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).1
      ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).2).1])]
  ring

theorem meanClass_streamPotential {d} (hab : a < b) (hd : 0 < d)
    {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => streamPotential d a b (M n) (qLength coord) (v n) (f n)) := by
  have hw := meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL contDiff_id hclass
  exact meanClass_divideRadius_moving U ha hcL hcR ε L hε hεone hL (meanClass_compactPrimitive U ha hcL hcR ε L hε hεone hL hab hd
      (fun n => contDiffOn_fst.mul (hf n))
      (fun n z hz hn => hs n z hz (right_ne_zero_of_mul hn)) hw M v)

theorem meanClass_streamBeta {d} (hab : a < b) (hd : 0 < d)
    {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) (w : PressureStream.Plane × PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => PressureStream.streamBeta w (streamPotential d a b (M n) (qLength coord) (v n) (f n))) := by
  have hD := ((meanClass_streamPotential U ha hcL hcR ε L hε hεone hL hab hd hf hs hclass M v).directional (0, w)).map (-ContinuousLinearMap.id ℝ ℝ)
  simp [
    _root_.neg_apply, ContinuousLinearMap.id_apply] at hD ⊢
  exact hD

end MovingSupportClass

section FiberDerivatives
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem fderiv_eq_on_radialFiber {f g : PressureStream.Lift S → ℝ} {z}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : ∀ r Y, f (r, (z.2.1, Y)) = g (r, (z.2.1, Y))) r Y :
    fderiv ℝ f z (r, ((0 : S), Y)) = fderiv ℝ g z (r, ((0 : S), Y)) := by
  let L : (ℝ × PressureStream.Plane) →L[ℝ] PressureStream.Lift S :=
    (ContinuousLinearMap.fst ℝ ℝ PressureStream.Plane).prod
      ((0 : (ℝ × PressureStream.Plane) →L[ℝ] S).prod (ContinuousLinearMap.snd ℝ ℝ PressureStream.Plane))
  have hi : HasFDerivAt (fun q => (q.1, (z.2.1, q.2))) L (z.1, z.2.2) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const z.2.1 _).prodMk hasFDerivAt_snd)
  have hff := hf.hasFDerivAt.comp (z.1, z.2.2) hi
  rw [(show (f ∘ fun q => (q.1, (z.2.1, q.2))) =
      (g ∘ fun q : ℝ × PressureStream.Plane => (q.1, (z.2.1, q.2))) by
      funext q
      exact he q.1 q.2)] at hff
  simpa [L] using (congrArg (fun A => A (r, Y)) (hff.unique (hg.hasFDerivAt.comp (z.1, z.2.2) hi)))

theorem graphDr_eq_on_radialFiber {f g} {z : PressureStream.Lift S}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : ∀ r Y, f (r, (z.2.1, Y)) = g (r, (z.2.1, Y)))
    k v :
    PressureStream.graphDr k ((0 : S), v) f z = PressureStream.graphDr k ((0 : S), v) g z := by
  simpa [PressureStream.graphDr, PressureStream.radialVector, Prod.smul_mk, smul_zero] using
    fderiv_eq_on_radialFiber hf hg he 1 (k z.1 • v)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem divideRadius_fiberLocal : PhysicalMeanDomain.FiberLocal (S := S) PressureStream.divideRadius := by
  intro f g s he r Y
  exact congrArg (fun x => x / r) (he r Y)

variable [FiniteDimensional ℝ S]

theorem divideRadius_contDiffOn {a b} (ha : 0 < a) {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (PressureStream.divideRadius f) (PhysicalMeanDomain.slowDomain U) :=
  divideRadius_fiberLocal.contDiffOn_of_supported
    (fun _ hf hs => PressureStream.divideRadius_contDiff ha hf hs) hU hf hs

end FiberDerivatives

section ActualIdentities
open LocalSignedRequest
variable {coord a b d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d)

include ha hab hd

theorem compactPrimitive_radial_identity M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v)
      (compactPrimitive d a b M (qLength coord) v f) z =
        f z - compactAlias d a b M (qLength coord) v f z := by
  let ell := qLength coord z.2.1
  have hA : 0 < ell := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hz)
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hg : ContDiff ℝ ∞ g := freezeSlow_contDiff U.isOpen hz hf
  have hgs : RadialAlias.RadiallySupported (ell * a) (ell * b) g :=
    fun p hp => hs (p.1, (z.2.1, p.2.2)) hz hp
  rw [graphDr_eq_on_radialFiber (((compactPrimitive_q_contDiffOn U ha hab hd M v hf hs).contDiffAt
      ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz)).differentiableAt (by simp) : DifferentiableAt ℝ (compactPrimitive d a b M (qLength coord) v f) z) ((physicalCompact_contDiff (mul_pos hA ha) (mul_lt_mul_of_pos_left hab hA) hd hg hgs M
      ((0 : PressureStream.Plane), v)).differentiable (by simp) z : DifferentiableAt ℝ (physicalCompact d (ell * a) (ell * b) M ((0 : PressureStream.Plane), v) g) z) (show ∀ r Y, compactPrimitive d a b M (qLength coord) v f (r, (z.2.1, Y)) =
      physicalCompact d (ell * a) (ell * b) M ((0 : PressureStream.Plane), v) g (r, (z.2.1, Y)) by
      intro r Y
      exact PhysicalMeanDomain.physicalCompact_fiberLocal d (ell * a) (ell * b) M v f g z.2.1 (fun _ _ => rfl) r Y)]
  rw [PressureStream.graphDr_eq_physical,
    physicalGraphDeriv_physicalCompact_global (mul_pos hA ha) (mul_lt_mul_of_pos_left hab hA) hd hg hgs]
  exact congrArg (fun x => f z - x) (PhysicalMeanDomain.physicalAlias_fiberLocal d (ell * a) (ell * b) M v g f z.2.1
      (fun _ _ => rfl) z.1 z.2.2)

theorem meanPressure_radial_identity M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v)
      (meanPressure d a b M hab (qLength coord) v f) z =
        f z - density a b hab (qLength coord) z * PressureStream.pressureMass f z.2.1 -
          compactAlias d a b M (qLength coord) v (pressureSource a b hab (qLength coord) f) z :=
  compactPrimitive_radial_identity U ha hab hd M v (pressureSource_q_contDiffOn U ha hab hf hs)
    (pressureSource_supported hab (ell := qLength coord) (U := U.carrier)
      (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) hs) hz

theorem streamPotential_q_contDiffOn M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (streamPotential d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  have hw : SupportedGauge a b (qLength coord) U.carrier (PressureStream.weightedSource f) :=
    fun z hz hn => hs z hz (right_ne_zero_of_mul hn)
  have hIc := compactPrimitive_q_contDiffOn U ha hab hd M v (contDiffOn_fst.mul hf) hw
  have hA := compactPrimitive_supportedGauge (M := M) ha hab hd (qLength coord) v U.isOpen
    (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) (contDiffOn_fst.mul hf) hw
  obtain ⟨c, e, L, hc, hce, _, hl, hC, hB, _⟩ := qLength_reference_bounds U ha hab
  exact divideRadius_contDiffOn hc U.isOpen hIc (fun z hz hn =>
    ⟨(hC _ hz).trans (hA z hz hn).1, (hA z hz hn).2.trans (hB _ hz)⟩)

theorem streamGamma_eq_desired_sub_alias M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier)
    (hr : z.1 ≠ 0) :
    PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v)
      (streamPotential d a b M (qLength coord) v f) z =
        f z - compactAlias d a b M (qLength coord) v (PressureStream.weightedSource f) z / z.1 := by
  have hw : SupportedGauge a b (qLength coord) U.carrier (PressureStream.weightedSource f) :=
    fun z hz hn => hs z hz (right_ne_zero_of_mul hn)
  have hId : DifferentiableAt ℝ
      (compactPrimitive d a b M (qLength coord) v (PressureStream.weightedSource f)) z :=
    ((compactPrimitive_q_contDiffOn U ha hab hd M v (contDiffOn_fst.mul hf) hw).contDiffAt ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz)).differentiableAt (by simp)
  change PressureStream.graphDr _ _ (PressureStream.divideRadius _) z +
    PressureStream.divideRadius (PressureStream.divideRadius _) z = _
  change PressureStream.graphDr _ _ (PressureStream.divideRadius _) z +
    PressureStream.divideRadius _ z / z.1 = _
  rw [PressureStream.graphDr_divideRadius (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v) hId hr,
    compactPrimitive_radial_identity U ha hab hd M v (f := PressureStream.weightedSource f) (contDiffOn_fst.mul hf) hw hz]
  dsimp [PressureStream.weightedSource]
  field_simp

theorem stream_divergence_zero M v
    w {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) {z : Point} (hz : z.2.1 ∈ U.carrier)
    (hr : z.1 ≠ 0) :
    PressureStream.graphDivergence (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v) w
      (PressureStream.streamBeta w (streamPotential d a b M (qLength coord) v f))
      (PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : PressureStream.Plane), v)
        (streamPotential d a b M (qLength coord) v f)) z = 0 := PressureStream.stream_divergence_zero ((0 : PressureStream.Plane), v) w
    (((streamPotential_q_contDiffOn U ha hab hd M v hf hs).contDiffAt
        ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz)).of_le (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)
    ((PressureStream.physicalSpeed_smooth d M hr).differentiableAt (by simp)) hr

end ActualIdentities

section AliasRepresentation
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def cutoffRadialDerivative (d a b : ℝ) (ell : S → ℝ)
    (z : PressureStream.Lift S) : ℝ :=
  (ell z.2.1)⁻¹ * deriv (physicalCutoff d a b) (radialRatio ell z)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem deriv_physicalCutoff_scale {l a b} (hl : 0 < l) (ha : 0 < a)
    (hab : a < b) d R :
    deriv (physicalCutoff d (l * a) (l * b)) R =
      l⁻¹ * deriv (physicalCutoff d a b) (R / l) := by
  rw [(show physicalCutoff d (l * a) (l * b) = fun x => physicalCutoff d a b (x / l) by
      funext x
      have h := physicalCutoff_scale hl ha hab d (x / l)
      rwa [mul_div_cancel₀ _ hl.ne'] at h)]
  calc
    _ = deriv (physicalCutoff d a b) (R / l) * (1 / l) := (((physicalCutoff_contDiff ha d b).differentiable (by simp) (R / l)).hasDerivAt.comp R
        ((hasDerivAt_id R).div_const l)).deriv
    _ = _ := by ring

theorem compactAlias_eq_movingTotal {a b d M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    ell v f
    z (hl : 0 < ell z.2.1) :
    compactAlias d a b M ell v f z = cutoffRadialDerivative d a b ell z *
      PressureStream.physicalTotal d (ell z.2.1 * a) M ((0 : S), v) f z := by
  rw [compactAlias, physicalAlias_eq_cutoff_derivative_global (mul_pos hl ha)
    (mul_lt_mul_of_pos_left hab hl) hd]
  rw [deriv_physicalCutoff_scale hl ha hab]
  rfl

theorem physicalTotal_anchor_eq {c a b d M} (hc : 0 < c) (hca : c ≤ a)
    (hab : a < b) (hd : 0 < d) v
    {f : PressureStream.Lift S → ℝ} (hs : RadialAlias.RadiallySupported a b f)
    (z : PressureStream.Lift S) (hz : a ≤ z.1) :
    PressureStream.physicalTotal d c M v f z = PressureStream.physicalTotal d a M v f z := by grind [PressureStream.physicalTotal, liftChart, normalizeSource_anchor_eq hc hca hab hd hs, normalizeSource_anchor_eq, powerChart_eq, hc.trans_le]

theorem compactAlias_reference {c a b d M} (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (hd : 0 < d) ell v
    {U} (hl : ∀ s ∈ U, 0 < ell s) (hleft : ∀ s ∈ U, c ≤ ell s * a)
    {f} (hs : SupportedGauge a b ell U f)
    z (hz : z.2.1 ∈ U) :
    compactAlias d a b M ell v f z = cutoffRadialDerivative d a b ell z *
      PressureStream.physicalTotal d c M ((0 : S), v) f z := by
  rw [compactAlias_eq_movingTotal ha hab hd ell v f z (hl _ hz)]
  by_cases hR : ell z.2.1 * a ≤ z.1
  · let g := PhysicalMeanDomain.freezeSlow z.2.1 f
    have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g :=
      fun p hp => hs (p.1, (z.2.1, p.2.2)) hz hp
    have h := physicalTotal_anchor_eq (M := M) hc (hleft _ hz)
      (mul_lt_mul_of_pos_left hab (hl _ hz)) hd ((0 : S), v) hgs z hR
    rw [physicalTotal_fiberLocal d c M v g f z.2.1 (fun _ _ => rfl) z.1 z.2.2,
      physicalTotal_fiberLocal d (ell z.2.1 * a) M v g f z.2.1 (fun _ _ => rfl) z.1 z.2.2] at h
    exact congrArg (fun t => cutoffRadialDerivative d a b ell z * t) h.symm
  · have hA : z.1 / ell z.2.1 < a :=
      (div_lt_iff₀ (hl _ hz)).2 (by linarith [lt_of_not_ge hR])
    simp [(show cutoffRadialDerivative d a b ell z = 0 by simp [cutoffRadialDerivative, radialRatio, deriv_physicalCutoff_zero_left ha hab hd hA, mul_zero]), zero_mul]

theorem cutoffRadialDerivative_contDiffOn {a} (ha : 0 < a) d b
    {ell} {U : Set S} (hell : ContDiffOn ℝ ∞ ell U) (hl : ∀ s ∈ U, 0 < ell s) :
    ContDiffOn ℝ ∞ (cutoffRadialDerivative d a b ell) (PhysicalMeanDomain.slowDomain U) := ((hell.comp contDiffOn_snd.fst (fun _ hz => hz)).inv (fun _ hz => (hl _ hz).ne')).mul
    (((contDiff_infty_iff_deriv.1 (physicalCutoff_contDiff ha d b)).2).comp_contDiffOn
      (radialRatio_contDiffOn hell hl))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The derivative of the actual cutoff is supported in one reserved
profile interval, independently of the source and transport frequency. -/
theorem cutoffRadialDerivative_interior_support {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d) :
    ∃ c e, a < c ∧ c < e ∧ e < b ∧ ∀ (ell : S → ℝ) (U : Set S),
      (∀ s ∈ U, 0 < ell s) → SupportedGauge c e ell U (cutoffRadialDerivative d a b ell) := by
  have haU : 0 < a ^ d := rpow_pos_of_pos ha d
  have hC : a ^ d < b ^ d := rpow_lt_rpow ha.le hab hd
  let cU := (2 * a ^ d + b ^ d) / 3
  let eU := (a ^ d + 2 * b ^ d) / 3
  have hD : a ^ d < cU := by dsimp [cU]; linarith
  have hB : cU < eU := by dsimp [cU, eU]; linarith
  have hcU : 0 < cU := haU.trans hD
  have heU : 0 < eU := hcU.trans hB
  let c := cU ^ d⁻¹
  let e := eU ^ d⁻¹
  have hac : a < c := by grind [rpow_rpow_inv ha.le hd.ne', rpow_rpow_inv, rpow_lt_rpow, inv_pos]
  have hce : c < e := rpow_lt_rpow hcU.le hB (inv_pos.2 hd)
  refine ⟨c, e, hac, hce, (show e < b by simpa [rpow_rpow_inv (ha.trans hab : 0 < b).le hd.ne'] using rpow_lt_rpow heU.le (show eU < b ^ d by dsimp [eU]; linarith) (inv_pos.2 hd)), ?_⟩
  intro ell U hl z hz hn
  have hA : z.1 / ell z.2.1 ∈ Icc c e := by
    constructor <;> apply le_of_not_gt <;> intro hlt <;> apply hn
    · dsimp [cutoffRadialDerivative, radialRatio]
      rw [(fun r (hr : r < c) ↦ show deriv (physicalCutoff d a b) r = 0 by
          by_cases hra : a ≤ r
          · grind [mul_zero, deriv_physicalCutoff, TemporalMeanUpdate.interiorCutoff_deriv_zero_left, powerChart_eq, rpow_lt_rpow, ha.trans_le, rpow_inv_rpow]
          · exact deriv_physicalCutoff_zero_left ha hab hd (lt_of_not_ge hra)) _ hlt, mul_zero]
    · dsimp [cutoffRadialDerivative, radialRatio]
      rw [(fun r hr ↦ show deriv (physicalCutoff d a b) r = 0 by
          rw [deriv_physicalCutoff ha (by linarith) d b]
          rw [(show deriv (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d)) (powerChart d a r) = 0 by
              apply TemporalMeanUpdate.interiorCutoff_deriv_zero_right hC
              change eU < powerChart d a r
              rw [powerChart_eq ha (by linarith) d, ← (rpow_inv_rpow heU.le hd.ne' : e ^ d = eU)]
              exact rpow_lt_rpow (ha.trans (hac.trans hce)).le hr hd), mul_zero]) _ hlt, mul_zero]
  exact ⟨by linarith [(le_div_iff₀ (hl _ hz)).1 hA.1],
    by linarith [(div_le_iff₀ (hl _ hz)).1 hA.2]⟩

theorem compactAlias_interior_support {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d) :
    ∃ c e, a < c ∧ c < e ∧ e < b ∧ ∀ (ell : S → ℝ) (U : Set S),
      (∀ s ∈ U, 0 < ell s) → ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift S → ℝ),
      SupportedGauge c e ell U (compactAlias d a b M ell v f) := by
  obtain ⟨c, e, hac, hce, heb, hs⟩ := cutoffRadialDerivative_interior_support (S := S) ha hab hd
  refine ⟨c, e, hac, hce, heb, ?_⟩
  intro ell U hl M v f z hz hn
  apply hs ell U hl z hz
  intro hA
  exact hn (by rw [compactAlias_eq_movingTotal ha hab hd ell v f z (hl _ hz), hA, zero_mul])

end AliasRepresentation

section PressureChanges
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem SupportedGauge.sub {a b} {ell} {U}
    {f g : PressureStream.Lift S → ℝ} (hf : SupportedGauge a b ell U f)
    (hg : SupportedGauge a b ell U g) : SupportedGauge a b ell U (fun z => f z - g z) := by
  intro z hz hn
  by_cases hA : f z = 0
  · exact hg z hz (fun hB => hn (by simp [hA, hB, sub_self]))
  · exact hf z hz hA

theorem meanPressure_sub_on {a b d M} (ha : 0 < a) hab (hd : 0 < d)
    ell v {U} (hU : IsOpen U)
    {f g}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hg : ContDiffOn ℝ ∞ g (PhysicalMeanDomain.slowDomain U))
    (hsf : SupportedGauge a b ell U f) (hsg : SupportedGauge a b ell U g)
    {z : PressureStream.Lift S} (hz : z.2.1 ∈ U) (hl : 0 < ell z.2.1) :
    meanPressure d a b M hab ell v (fun p => f p - g p) z =
      meanPressure d a b M hab ell v f z - meanPressure d a b M hab ell v g z := by
  let F := PhysicalMeanDomain.freezeSlow z.2.1 f
  let G := PhysicalMeanDomain.freezeSlow z.2.1 g
  rw [meanPressure_eq_fixed hab d M ell v _ z hl,
    meanPressure_eq_fixed hab d M ell v f z hl,
    meanPressure_eq_fixed hab d M ell v g z hl]
  rw [← PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
    M (mul_lt_mul_of_pos_left hab hl) v (fun p => F p - G p) (fun p => f p - g p)
    z.2.1 (fun _ _ => rfl) z.1 z.2.2,
    congrFun (MeanIncrementBounds.meanPressure_sub (mul_pos hl ha) (mul_lt_mul_of_pos_left hab hl)
      hd (freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ F) (freezeSlow_contDiff hU hz hg : ContDiff ℝ ∞ G) (fun p hp => hsf (p.1, (z.2.1, p.2.2)) hz hp : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) F) (fun p hp => hsg (p.1, (z.2.1, p.2.2)) hz hp : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) G) M v) z, (PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
          M (mul_lt_mul_of_pos_left hab hl) v F f z.2.1 (fun _ _ => rfl) z.1 z.2.2), (PhysicalMeanDomain.meanPressure_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b)
          M (mul_lt_mul_of_pos_left hab hl) v G g z.2.1 (fun _ _ => rfl) z.1 z.2.2)]

end PressureChanges

section MovingPressureChanges
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hd in
theorem meanClass_meanPressure_change {α} {f g : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hsf : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hsg : ∀ n, SupportedGauge a b (qLength coord) U.carrier (g n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α (f - g))
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n z => meanPressure d a b (M n) hab (qLength coord) (v n) (f n) z -
        meanPressure d a b (M n) hab (qLength coord) (v n) (g n) z) := by
  apply MeanRankUpdate.meanClass_congr_on
    (meanClass_meanPressure U ha hcL hcR ε L hε hεone hL hab hd
      (fun n => (hf n).sub (hg n)) (fun n => (hsf n).sub (hsg n)) hclass M v)
  intro n z hz
  have hzu := ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz).1
  exact (meanPressure_sub_on ha hab hd (qLength coord) (v n) U.isOpen (hf n) (hg n)
    (hsf n) (hsg n) hzu (qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hzu))).symm

end MovingPressureChanges

section MovingTemporal
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

theorem meanClass_liftedTorusAverage_moving {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => MeanMomentBounds.liftedTorusAverage (f n)) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  refine ⟨hclass.weight_nonneg, fun n => (PhysicalMeanDomain.liftedTorusAverage_contDiffOn
    U.isOpen (hf n)).mono (fun p hp => ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).1 hp).1), ?_⟩
  intro m
  obtain ⟨C, hC, k, hb⟩ := hclass.bounds m
  refine ⟨C, hC, k, ?_⟩
  intro n p hp j hj
  obtain ⟨c, _, _, hcf, he⟩ := PhysicalMeanDomain.exists_fiber_localization U.isOpen (((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).1 hp).1) (hf n)
  have hA := PhysicalMeanDomain.liftedTorusAverage_jet_bound hcf j p
    (majorant st (fun _ x => st.zeta x) α C k n p) (fun Y => by
      rw [he.jet_eq j p.1 Y]
      exact hb n (p.1, (p.2.1, Y)) hp j hj)
  rwa [(PhysicalMeanDomain.liftedTorusAverage_fiberLocal.germ he).jet_eq j p.1 p.2.2] at hA

theorem meanClass_centered_moving {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => TemporalMeanUpdate.centered (f n)) :=
  MeanIncrementBounds.Class.sub hclass
    (meanClass_liftedTorusAverage_moving U ha hcL hcR ε L hε hεone hL hf hclass)

theorem meanClass_temporalInverse_moving {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => TemporalMeanUpdate.temporalInverse (f n)) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  refine ⟨hclass.weight_nonneg, fun n => (PhysicalMeanDomain.temporalInverse_contDiffOn
    U.isOpen (hf n) (hp n)).mono
      (fun p hp => ((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).1 hp).1), ?_⟩
  intro m
  obtain ⟨K, hK, hA⟩ := UniformFourierAlias.realInverse_finiteJets
    (P := ℝ × PressureStream.Plane) .temporal m
  obtain ⟨C, hC, k, hb⟩ := hclass.bounds (m + 5)
  refine ⟨K * C, mul_nonneg hK hC, k, ?_⟩
  intro n p hpu j hj
  obtain ⟨c, _, hcs, hcf, he⟩ := PhysicalMeanDomain.exists_fiber_localization U.isOpen (((movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL p).1 hpu).1) (hf n)
  let B := majorant st (fun _ x => st.zeta x) α C k n p
  have ho := hA _ {(p.1, p.2.1)} B (UniformFourierAlias.toProduct_smooth hcf)
    (fun q => PhysicalMeanDomain.localize_periodic hcs (hp n) q.1 q.2 : UniformFourierAlias.ParameterPeriodic
      (UniformFourierAlias.toProduct (PhysicalMeanDomain.localize c (f n)))) (majorant_nonneg st _ α hC k n p (st.zeta_nonneg p hpu) : 0 ≤ B) (show ∀ i ≤ m + 5, ∀ q ∈ ({(p.1, p.2.1)} : Set (ℝ × PressureStream.Plane)), ∀ Y,
      ‖iteratedFDeriv ℝ i (UniformFourierAlias.toProduct (PhysicalMeanDomain.localize c (f n))) (q, Y)‖ ≤ B by
        intro i hi q hq Y
        rcases mem_singleton_iff.1 hq with rfl
        rw [UniformFourierAlias.norm_iteratedFDeriv_toProduct, he.jet_eq i p.1 Y]
        exact hb n (p.1, (p.2.1, Y)) hpu i hi) j hj (p.1, p.2.1) (mem_singleton _) p.2.2
  rw [← UniformFourierAlias.norm_iteratedFDeriv_fromProduct] at ho
  change ‖iteratedFDeriv ℝ j (TemporalMeanUpdate.temporalInverse (PhysicalMeanDomain.localize c (f n))) p‖ ≤ K * B at ho
  rw [(PhysicalMeanDomain.temporalInverse_fiberLocal.germ he).jet_eq j p.1 p.2.2] at ho
  exact ho.trans_eq (by dsimp [B, majorant]; ring)

theorem meanClass_desiredIncrement_moving {h α} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => TemporalMeanUpdate.desiredIncrement h n (f n)) := by
  change MeanClass _ α (fun n z => -TemporalMeanUpdate.chartPrefactor h n *
    TemporalMeanUpdate.temporalInverse (TemporalMeanUpdate.centered (f n)) z)
  simpa [TemporalMeanUpdate.desiredIncrement, _root_.neg_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, neg_mul] using ((TemporalMeanUpdate.meanClass_chartPrefactor_all hh hscale (meanClass_temporalInverse_moving U ha hcL hcR ε L hε hεone hL
          (fun n => PhysicalMeanDomain.centered_contDiffOn U.isOpen (hf n))
          (fun n => PhysicalMeanDomain.centered_periodicOn (hp n)) (meanClass_centered_moving U ha hcL hcR ε L hε hεone hL hf hclass))).map
        (-ContinuousLinearMap.id ℝ ℝ))

theorem meanClass_temporalAtIndex_moving {h α} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) D
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => MeanChartCompatibility.temporalAtIndex h n (index n) (f n)) :=
  MeanChartCompatibility.meanClass_temporalAtIndex_of_native _ index D hgap
    (meanClass_desiredIncrement_moving U ha hcL hcR ε L hε hεone hL hh hscale hf hp hclass)

end MovingTemporal

section TemporalLocal
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
theorem temporalAtIndex_fiberLocal h n i :
    PhysicalMeanDomain.FiberLocal (S := S) (MeanChartCompatibility.temporalAtIndex h n i) := by
  intro f g s he r Y
  rw [MeanChartCompatibility.temporalAtIndex_eq_native, MeanChartCompatibility.temporalAtIndex_eq_native]
  exact congrArg (fun z => MeanChartCompatibility.commonRatio h n i * z)
    (PhysicalMeanDomain.desiredIncrement_fiberLocal h n f g s he r Y)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
theorem temporalAtIndex_supportedGauge h n i {a b}
    {ell} {U} {f : PressureStream.Lift S → ℝ}
    (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (MeanChartCompatibility.temporalAtIndex h n i f) := by
  intro z hz hn
  let g := PhysicalMeanDomain.freezeSlow z.2.1 f
  have hgs : RadialAlias.RadiallySupported (ell z.2.1 * a) (ell z.2.1 * b) g :=
    fun p hp => hs (p.1, (z.2.1, p.2.2)) hz hp
  exact MeanChartCompatibility.temporalAtIndex_supported h n i hgs (fun hA => hn ((temporalAtIndex_fiberLocal h n i g f z.2.1 (fun _ _ => rfl) z.1 z.2.2).symm.trans hA))


theorem temporalAtIndex_contDiffOn h n i {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) :
    ContDiffOn ℝ ∞ (MeanChartCompatibility.temporalAtIndex h n i f) (PhysicalMeanDomain.slowDomain U) :=
  (temporalAtIndex_fiberLocal h n i).contDiffOn_of_periodic
    (fun _ hf hp => MeanChartCompatibility.temporalAtIndex_smooth h n i hf hp) hU hf hp

end TemporalLocal

section AliasClass
open LocalSignedRequest WeightedClasses

noncomputable def cutoffRadialDerivativeModel (d a b : ℝ) (y : MeanRankUpdate.ModelPoint) : ℝ :=
  (sqrt y.1)⁻¹ * deriv (physicalCutoff d a b) (y.2.1 / sqrt y.1)

theorem cutoffRadialDerivativeModel_contDiffOn {a} (ha : 0 < a) d b :
    ContDiffOn ℝ ∞ (cutoffRadialDerivativeModel d a b) PhysicalCoordinateBounds.positiveTime := by
  intro y hy
  have hp : 0 < sqrt y.1 := sqrt_pos.2 hy
  have hr : ContDiffAt ℝ ∞ (fun x => sqrt x.1) y :=
    contDiffAt_fst.sqrt (ne_of_gt hy)
  exact ((hr.inv hp.ne').mul (((contDiff_infty_iff_deriv.1 (physicalCutoff_contDiff ha d b)).2).contDiffAt.comp y
    (contDiffAt_snd.fst.div hr hp.ne'))).contDiffWithinAt

theorem cutoffRadialDerivative_q_eq_kernel coord d a b :
    cutoffRadialDerivative d a b (qLength coord) =
      MeanRankUpdate.chartKernel coord (cutoffRadialDerivativeModel d a b) := rfl

theorem cutoffRadialDerivative_q_finiteJets {coord qlo qhi rlo rhi a}
    (hc : 0 < coord) (hc1 : coord < 1) (hqlo : 0 < qlo) (ha : 0 < a) d b
    {V : Set MeanRankUpdate.ChartPoint}
    (hT : ∀ z ∈ V, MeanRankUpdate.chartInput z ∈ PhysicalCoordinateBounds.positiveTime)
    (hq : ∀ z ∈ V, MeanRankUpdate.chartQ coord z ∈ Icc qlo qhi)
    (hR : ∀ z ∈ V, z.1 ∈ Icc rlo rhi) m :
    ∃ B, 0 ≤ B ∧ JetBounds.FiniteJetBound m (cutoffRadialDerivative d a b (qLength coord)) V B := by
  rw [cutoffRadialDerivative_q_eq_kernel]
  exact MeanRankUpdate.chartKernel_finiteJetBounds hc hc1 hqlo hT hq hR
    (cutoffRadialDerivativeModel_contDiffOn ha d b) m

variable {coord a b d : ℝ} (U : SlowRegion coord) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
include ha hab hd

theorem compactAlias_q_contDiffOn M v {f : Point → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ ∞ (compactAlias d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, L, hc, hce, _, hl, hA, hB, _⟩ := qLength_reference_bounds U ha hab
  have hC := cutoffRadialDerivative_contDiffOn ha d b
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)) hl
  apply (hC.mul (physicalTotal_contDiffOn (M := M) hc hce hd v U.isOpen hf (fun z hz hn =>
      ⟨(hA _ hz).trans (hs z hz hn).1, (hs z hz hn).2.trans (hB _ hz)⟩ : PhysicalMeanDomain.SupportedOn c e U.carrier f))).congr
  intro z hz
  exact compactAlias_reference hc ha hab hd (qLength coord) v hl hA hs z hz

theorem compactAlias_q_supportedGauge M v (f : Point → ℝ) :
    SupportedGauge a b (qLength coord) U.carrier (compactAlias d a b M (qLength coord) v f) := by
  intro z hz hn
  have hA := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hz)
  exact physicalAlias_supported (mul_pos hA ha) (mul_lt_mul_of_pos_left hab hA) hd M ((0 : PressureStream.Plane), v) f hn

theorem localBandJets_compactAlias {ε L} {α} {f : ℕ → Point → ℝ}
    (hε : ∀ n, 0 < ε n) (hL : ∀ n, 1 ≤ L n)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hb : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L α
      (fun n => compactAlias d a b (M n) (qLength coord) (v n) (f n)) := by
  obtain ⟨c, e, R, hc, hce, _, hl, hC, hE, _⟩ := qLength_reference_bounds U ha hab
  have hD (n : ℕ) : PhysicalMeanDomain.SupportedOn c e U.carrier (f n) := fun z hz hn =>
    ⟨(hC _ hz).trans (hs n z hz hn).1, (hs n z hz hn).2.trans (hE _ hz)⟩
  intro m
  obtain ⟨C, hC0, k, hH⟩ := hb m
  obtain ⟨K, hK, hG⟩ := physicalIntegrals_finiteJets_local (S := PressureStream.Plane) hc hce hd c e m
  let V : Set Point := {z | z.2.1 ∈ U.carrier ∧ z.1 ∈ Icc c e}
  obtain ⟨B, hB, hF⟩ := cutoffRadialDerivative_q_finiteJets U.coord_pos U.coord_lt_one U.qlo_pos ha d b
    (V := V) (fun z hz => U.time_pos z.2.1 hz.1) (fun z hz => U.q_mem z.2.1 hz.1) (fun _ hz => hz.2) m
  refine ⟨(2 : ℝ) ^ m * B * K * C, by positivity, k, ?_⟩
  intro n z hz j hj
  have hA : 0 ≤ C * ε n ^ α * L n ^ k :=
    mul_nonneg (mul_nonneg hC0 (rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) k)
  by_cases hr : z.1 ∈ Ioo c e
  · have hJ := physicalTotal_contDiffOn (M := M n) hc hce hd (v n) U.isOpen (hf n) (hD n)
    rw [MeanRankUpdate.iteratedFDeriv_congr_germ (show compactAlias d a b (M n) (qLength coord) (v n) (f n) =ᶠ[𝓝 z]
        (fun x => cutoffRadialDerivative d a b (qLength coord) x *
          PressureStream.physicalTotal d c (M n) ((0 : PressureStream.Plane), v n) (f n) x) by
        filter_upwards [(PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz] with x hx
        exact compactAlias_reference hc ha hab hd (qLength coord) (v n) hl hC (hs n) x hx) j]
    exact (product_jet_bound (PhysicalMeanDomain.slowDomain_open U.isOpen) (cutoffRadialDerivative_contDiffOn ha d b
        ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)) hl) hJ hz hj hB
        (mul_nonneg hK hA) (fun i hi => hF i hi z ⟨hz, hr.1.le, hr.2.le⟩)
        (fun i hi => (hG U.carrier U.isOpen (M n) (v n) (f n) (hf n) (hD n) _ hA z hz
          ⟨hr.1.le, hr.2.le⟩ (fun q hq R hR Y => hH n (R, (z.2.1, Y)) hz q hq) i hi).2)).trans_eq (by ring)
  · rw [PhysicalMeanDomain.jet_zero_outside U.isOpen (compactAlias_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n))
      ((fun n ↦ ((fun z hz hn =>
          ⟨(hC _ hz).trans (compactAlias_q_supportedGauge U ha hab hd (M n) (v n) (f n) z hz hn).1,
            (compactAlias_q_supportedGauge U ha hab hd (M n) (v n) (f n) z hz hn).2.trans (hE _ hz)⟩) : PhysicalMeanDomain.SupportedOn c e U.carrier
      (compactAlias d a b (M n) (qLength coord) (v n) (f n)))) n) hz hr j, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) k)

variable {cL cR : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

theorem meanClass_compactAlias {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => compactAlias d a b (M n) (qLength coord) (v n) (f n)) := by
  obtain ⟨c, e, hac, _, heb, hA⟩ := compactAlias_interior_support (S := PressureStream.Plane) ha hab hd
  exact localBandJets_meanClass_of_gaugeInteriorSupport U ha hcL hcR ε L hε hεone hL hac heb
    (fun n => compactAlias_q_contDiffOn U ha hab hd (M n) (v n) (hf n) (hs n))
    (fun n => hA (qLength coord) U.carrier
      (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs)) (M n) (v n) (f n))
    (localBandJets_compactAlias U ha hab hd hε hL hf hs
      (meanClass_moving_localBandJets U ha hcL hcR ε L hε hεone hL hf hs hclass) M v)

theorem meanClass_dividedCompactAlias {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => PressureStream.divideRadius (compactAlias d a b (M n) (qLength coord) (v n) (f n))) := by simp_all [meanClass_divideRadius_moving, meanClass_compactAlias]

theorem meanClass_streamGamma {α} {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => PressureStream.streamGamma (PressureStream.physicalSpeed d (M n)) ((0 : PressureStream.Plane), v n)
        (streamPotential d a b (M n) (qLength coord) (v n) (f n))) := by
  apply MeanRankUpdate.meanClass_congr_on (MeanIncrementBounds.Class.sub hclass (meanClass_dividedCompactAlias U ha hab hd hcL hcR ε L hε hεone hL
      (f := fun n => PressureStream.weightedSource (f n))
      (fun n => contDiffOn_fst.mul (hf n)) (fun n z hz hn => hs n z hz (right_ne_zero_of_mul hn)) (meanClass_radialMultiply_moving U ha hcL hcR ε L hε hεone hL contDiff_id hclass) M v))
  intro n z hz
  have hzm := (movingStrip_domain U a b cL cR ha hcL hcR ε L hε hεone hL z).1 hz
  exact streamGamma_eq_desired_sub_alias U ha hab hd (M n) (v n) (hf n) (hs n) hzm.1 (ne_of_gt (by
      simpa [zero_mul] using (lt_div_iff₀ (qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hzm.1))).1 (ha.trans hzm.2.1 : 0 < z.1 / qLength coord z.2.1)) : z.1 ≠ 0)

end AliasClass

section MovingStageClasses
open LocalSignedRequest WeightedClasses
variable {coord a b cL cR d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)

include hab hd

theorem meanClass_temporalStreamPotential {h α} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) D
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => streamPotential d a b (M n) (qLength coord) (v n)
        (MeanChartCompatibility.temporalAtIndex h n (index n) (f n))) :=
  meanClass_streamPotential U ha hcL hcR ε L hε hεone hL hab hd
    (fun n => temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
    (fun n => temporalAtIndex_supportedGauge h n (index n) (hs n))
    (meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hf hp hclass) M v

theorem meanClass_temporalStreamGamma {h α} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) D
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α
      (fun n => PressureStream.streamGamma (PressureStream.physicalSpeed d (M n)) ((0 : PressureStream.Plane), v n)
        (streamPotential d a b (M n) (qLength coord) (v n)
          (MeanChartCompatibility.temporalAtIndex h n (index n) (f n)))) :=
  meanClass_streamGamma U ha hab hd hcL hcR ε L hε hεone hL
    (fun n => temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
    (fun n => temporalAtIndex_supportedGauge h n (index n) (hs n))
    (meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hf hp hclass) M v

omit hab hd in
theorem streamBeta_smul_direction {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) w (f : ℝ × E → ℝ) :
    PressureStream.streamBeta (r • w) f = fun z => r • PressureStream.streamBeta w f z := by
  funext z
  change -fderiv ℝ f z ((0 : ℝ), r • w) = r • -fderiv ℝ f z ((0 : ℝ), w)
  rw [show ((0 : ℝ), r • w) = r • ((0 : ℝ), w) by simp]
  simp only [map_smul, smul_neg]

theorem meanClass_scaledTemporalStreamBeta {h α} (hh : 0 ≤ h)
    (hscale : ∀ n, ChartScales.S n ≤ L n) (index : ℕ → ℕ) D
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D) {f : ℕ → Point → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hclass : MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) (w : PressureStream.Plane × PressureStream.Plane) :
    MeanClass (movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL) (α + 1)
      (fun n => PressureStream.streamBeta (ε n • w)
        (streamPotential d a b (M n) (qLength coord) (v n)
          (MeanChartCompatibility.temporalAtIndex h n (index n) (f n)))) := by
  let st := movingStripData U a b cL cR ha hcL hcR ε L hε hεone hL
  simpa [streamBeta_smul_direction] using (meanClass_streamBeta U ha hcL hcR ε L hε hεone hL hab hd
      (fun n => temporalAtIndex_contDiffOn h n (index n) U.isOpen (hf n) (hp n))
      (fun n => temporalAtIndex_supportedGauge h n (index n) (hs n)) (meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hf hp hclass) M v w).band_smul (show BandBound st 1 ε by
      have he := bandBound_rpow st 1
      simp [rpow_one] at he
      exact he)

end MovingStageClasses

section ActualStateClasses
open LocalSignedRequest WeightedClasses
variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData PressureStream.Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)

include hd hell

theorem reconstructState_pressure_change_class
    c (u v : CorrectionState.State Point) {α}
    (hf : ∀ n, ContDiffOn ℝ ∞ (u.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hg : ∀ n, ContDiffOn ℝ ∞ (v.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hsf : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.gr c n))
    (hsg : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (v.gr c n))
    (hclass : MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.gr c - v.gr c)) :
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α ((reconstructState g c u).pressure - (reconstructState g c v).pressure) := by
  have he := meanClass_meanPressure_change U ha g.radial.inner_lt_outer hd hcL hcR ε L hε hεone hL hf hg hsf hsg hclass
      g.radial.frequency (fun _ => g.radial.radialDirection)
  simp [reconstructState, hell] at he ⊢
  exact he

theorem temporalIncrementState_classes
    {h α} (hh : 0 ≤ h) (hscale : ∀ n, ChartScales.S n ≤ L n) index D
    (hgap : ∀ n, ChartScales.nativeIndex h n ≤ index n + D)
    axial
    c (u : CorrectionState.State Point)
    (heps : c.operators.epsilon = ε)
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    (hcθ : MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.thetaResidual c))
    (hcz : MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (u.axialResidual c)) :
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      (α + 1) (temporalIncrementState g h index axial c u).radial ∧
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (temporalIncrementState g h index axial c u).angular ∧
    MeanClass (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
      α (temporalIncrementState g h index axial c u).axial := by
  have hB := meanClass_scaledTemporalStreamBeta U ha g.radial.inner_lt_outer hd hcL hcR ε L hε hεone hL
    hh hscale index D hgap hz hpz hsz hcz g.radial.frequency (fun _ => g.radial.radialDirection) axial
  have hT := meanClass_temporalAtIndex_moving U ha hcL hcR ε L hε hεone hL hh hscale index D hgap hθ hpθ hcθ
  simpa [temporalIncrementState, temporalPotential, hell, heps] using And.intro hB (And.intro hT (meanClass_temporalStreamGamma U ha g.radial.inner_lt_outer hd hcL hcR ε L hε hεone hL
      hh hscale index D hgap hz hpz hsz hcz g.radial.frequency (fun _ => g.radial.radialDirection)))

end ActualStateClasses

section DifferentialSupport
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem fderiv_apply_supportedGauge {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f}
    (hs : SupportedGauge a b ell U f) (w : PressureStream.Lift S → PressureStream.Lift S) :
    SupportedGauge a b ell U (fun z => fderiv ℝ f z (w z)) := by
  intro z hz hn
  have hA := iteratedFDeriv_supportedGauge_fiber hU hell hs hz 1
  apply @hA z
  intro hB
  change iteratedFDeriv ℝ 1 f z = 0 at hB
  exact hn (by simpa [iteratedFDeriv_one_apply, _root_.zero_apply] using (congrArg (fun T => T (fun _ => w z)) hB))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem divideRadius_supportedGauge {a b} {ell} {U}
    {f : PressureStream.Lift S → ℝ} (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (PressureStream.divideRadius f) := by
  intro z hz hn
  exact hs z hz (fun hA => hn (by simp [PressureStream.divideRadius, hA, zero_div]))

theorem streamBeta_supportedGauge {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f}
    (hs : SupportedGauge a b ell U f) (w : S × PressureStream.Plane) :
    SupportedGauge a b ell U (PressureStream.streamBeta w f) := by
  intro z hz hn
  apply fderiv_apply_supportedGauge hU hell hs (fun _ => (0, w)) z hz
  exact fun hA => hn (by simp [PressureStream.streamBeta, PressureStream.graphDz, hA, neg_zero])

theorem streamGamma_supportedGauge {a b} {ell} {U}
    (hU : IsOpen U) (hell : ContinuousOn ell U) {f}
    (hs : SupportedGauge a b ell U f) k (v : S × PressureStream.Plane) :
    SupportedGauge a b ell U (PressureStream.streamGamma k v f) := by
  intro z hz hn
  by_contra hA
  exact hn (by simp [PressureStream.streamGamma, PressureStream.divideRadius, (show PressureStream.graphDr k v f z = 0 by
      by_contra hd
      exact hA (fderiv_apply_supportedGauge hU hell hs (PressureStream.radialVector k v) z hz hd)), (show f z = 0 by
      by_contra hf
      exact hA (hs z hz hf)), zero_div, add_zero])

theorem streamPotential_supportedGauge {a b d M} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    ell v {U} (hU : IsOpen U)
    (hl : ∀ s ∈ U, 0 < ell s) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U)) (hs : SupportedGauge a b ell U f) :
    SupportedGauge a b ell U (streamPotential d a b M ell v f) :=
  divideRadius_supportedGauge (compactPrimitive_supportedGauge (M := M) ha hab hd ell v hU hl
    (contDiffOn_fst.mul hf) (fun z hz hn => hs z hz (right_ne_zero_of_mul hn)))

end DifferentialSupport

section ActualStateIdentities
open LocalSignedRequest
variable {coord : ℝ} (U : SlowRegion coord) (g : GaugeData PressureStream.Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hell : ∀ n, g.length n = qLength coord)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)

include ha hd hell

theorem reconstructState_radial_identity n
    (hf : ContDiffOn ℝ ∞ (u.gr c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.gr c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) :
    PressureStream.graphDr (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : PressureStream.Plane), g.radial.radialDirection) ((reconstructState g c u).pressure n) z =
        u.gr c n z - density g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n) z *
          PressureStream.pressureMass (u.gr c n) z.2.1 -
        compactAlias g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
          (g.length n) g.radial.radialDirection
          (pressureSource g.radial.inner g.radial.outer g.radial.inner_lt_outer (g.length n) (u.gr c n)) z := by grind [reconstructState, meanPressure_radial_identity, g.radial.inner_lt_outer]

theorem temporalAxialDifference_eq_dividedAlias h index n
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) (hr : z.1 ≠ 0) :
    temporalAxialDifference g h index c u n z =
      compactAlias g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        (g.length n) g.radial.radialDirection
        (PressureStream.weightedSource (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n))) z / z.1 := by
  simp [temporalAxialDifference, temporalPotential, hell]
  rw [streamGamma_eq_desired_sub_alias U ha g.radial.inner_lt_outer hd (g.radial.frequency n)
    g.radial.radialDirection (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
    (temporalAtIndex_supportedGauge h n (index n) hs) hz hr]
  ring

theorem temporalIncrementState_divergence_zero h index
    axial n
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hs : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    {z : Point} (hz : z.2.1 ∈ U.carrier) (hr : z.1 ≠ 0) :
    PressureStream.graphDivergence (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n))
      ((0 : PressureStream.Plane), g.radial.radialDirection) (c.operators.epsilon n • axial)
      ((temporalIncrementState g h index axial c u).radial n)
      ((temporalIncrementState g h index axial c u).axial n) z = 0 := by
  simpa [temporalIncrementState, temporalPotential, hell] using
    stream_divergence_zero U ha g.radial.inner_lt_outer hd (g.radial.frequency n)
      g.radial.radialDirection (c.operators.epsilon n • axial)
      (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
      (temporalAtIndex_supportedGauge h n (index n) hs) hz hr

theorem temporalIncrementState_supportedGauge h index
    axial n
    (hf : ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hp : PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    (hsθ : SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.thetaResidual c n)) :
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).radial n) ∧
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).angular n) ∧
    SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier
      ((temporalIncrementState g h index axial c u).axial n) := by
  have hL : ContinuousOn (qLength coord) U.carrier :=
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)).continuousOn
  have hA := streamPotential_supportedGauge (M := g.radial.frequency n) ha g.radial.inner_lt_outer hd
    (qLength coord) g.radial.radialDirection U.isOpen
    (fun s hs => qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs))
    (temporalAtIndex_contDiffOn h n (index n) U.isOpen hf hp)
    (temporalAtIndex_supportedGauge h n (index n) hsz)
  have hB := streamBeta_supportedGauge U.isOpen hL hA (c.operators.epsilon n • axial)
  simpa [temporalIncrementState, temporalPotential, hell] using
    And.intro hB (And.intro (temporalAtIndex_supportedGauge h n (index n) hsθ) (streamGamma_supportedGauge U.isOpen hL hA
        (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n)) ((0 : PressureStream.Plane), g.radial.radialDirection)))

end ActualStateIdentities

end

end NavierStokes.VariableGaugeMean
