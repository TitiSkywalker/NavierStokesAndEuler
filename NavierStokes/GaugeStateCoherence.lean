module

public import NavierStokes.VariableGaugeMean
public import NavierStokes.PhysicalResidualNaturality
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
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
public import Lean.Meta.Tactic.NormCast
open Real

@[expose] public section

/-!
# Coherence of the actual moving-gauge pressure reconstruction

The hypotheses transport the primitive gauge data and the incoming state on
whole radial/torus fibers.  The recomputed pressure and retained cutoff alias
are obtained from their genuine integral definitions.
-/

namespace NavierStokes.GaugeStateCoherence

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open PhysicalResidualNaturality

abbrev Plane := PressureStream.Plane

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The actual invertible map on the universal cover. -/
noncomputable def chartEquiv (l : ℝ) (hl : l ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ) :
    PressureStream.Lift S ≃L[ℝ] PressureStream.Lift T :=
  (scalarEquiv ℝ l hl).prodCongr
    (P.prodCongr (CommonCoverSolve.coverPower k))

@[simp] theorem chartEquiv_apply l hl (P : S ≃L[ℝ] T) k
    z :
    chartEquiv l hl P k z = (l * z.1, (P z.2.1, TemporalMeanUpdate.coverMap k z.2.2)) := by simp [chartEquiv, ContinuousLinearEquiv.prodCongr_apply, scalarEquiv_apply, smul_eq_mul, MeanChartCompatibility.coverMap_eq_coverPower]

theorem coverPull_eq l hl P k
    u (f : PressureStream.Lift T → ℝ) (z : PressureStream.Lift S) :
    MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u f z =
      u * f (chartEquiv l hl P k z) := by
  rw [chartEquiv_apply]
  rfl

/-! ## Whole-fiber locality of the actual gauge operators -/

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_fiberLocal a b hab (ell : S → ℝ) :
    PhysicalMeanDomain.FiberLocal (VariableGaugeMean.pressureSource a b hab ell) := by
  intro f g s he r Y
  unfold VariableGaugeMean.pressureSource
  rw [he r Y, show PressureStream.pressureMass f s = PressureStream.pressureMass g s from
    PhysicalMeanDomain.liftedPressureMass_fiberLocal f g s he r Y]

theorem meanPressure_fiberLocal d a b M hab (ell : S → ℝ) (v : Plane) :
    PhysicalMeanDomain.FiberLocal (VariableGaugeMean.meanPressure d a b M hab ell v) := by
  intro f g s he r Y
  exact VariableGaugeMean.compactPrimitive_fiberLocal d a b M ell v _ _ s
    (pressureSource_fiberLocal a b hab ell f g s he) r Y

theorem meanPressure_congr_profile {d a b d' a' b'} {hab} {hab'}
    (hd : d = d') (ha : a = a') (hb : b = b') M ell
    (v : Plane) (f : PressureStream.Lift S → ℝ) :
    VariableGaugeMean.meanPressure d a b M hab ell v f =
      VariableGaugeMean.meanPressure d' a' b' M hab' ell v f := by
  subst d'
  subst a'
  subst b'
  rfl

/-- The scalar whose negative is the radial component of `pressureAliasState`. -/
noncomputable def pressureAlias (d a b M : ℝ) (hab : a < b) (ell : S → ℝ)
    (v : Plane) (f : PressureStream.Lift S → ℝ) : PressureStream.Lift S → ℝ :=
  VariableGaugeMean.compactAlias d a b M ell v
    (VariableGaugeMean.pressureSource a b hab ell f)

theorem pressureAlias_eq_fixed {a b} hab d M ell
    v f (z : PressureStream.Lift S)
    (hl : 0 < ell z.2.1) :
    pressureAlias d a b M hab ell v f z =
      PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hl) v f z := PhysicalMeanDomain.physicalAlias_fiberLocal d (ell z.2.1 * a) (ell z.2.1 * b) M v
    _ _ z.2.1 (fun r Y => VariableGaugeMean.pressureSource_eq_fixed hab ell f
      (r, (z.2.1, Y)) hl) z.1 z.2.2

theorem pressureAlias_congr_endpoints {a b a' b'} {hab} {hab'}
    (ha : a = a') (hb : b = b') d M (v : Plane)
    f (z : PressureStream.Lift S) :
    PressureStream.pressureAlias d a b M hab v f z =
      PressureStream.pressureAlias d a' b' M hab' v f z := by
  subst a'
  subst b'
  rfl

/-! ## Recomputed pressure from transported primitive data -/

/-- Only primitive gauge data are compared: profile endpoints, exponent,
length and actual radial transport vector. -/
structure GaugeOn (V : Set S) (l : ℝ) (P : S →L[ℝ] T) (k : ℕ)
    (g : VariableGaugeMean.GaugeData S) (r : VariableGaugeMean.GaugeData T)
    (n nr : ℕ) : Prop where
  exponent : r.radial.exponent = g.radial.exponent
  inner : r.radial.inner = g.radial.inner
  outer : r.radial.outer = g.radial.outer
  positive : ∀ s ∈ V, 0 < g.length n s
  length : ∀ s ∈ V, r.length nr (P s) = l * g.length n s
  frequency : g.radial.frequency n • TemporalMeanUpdate.coverMap k g.radial.radialDirection =
    (r.radial.frequency nr * l ^ g.radial.exponent) • r.radial.radialDirection

theorem reconstructState_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) k
    {V} {U} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    g gr
    C
    Cr
    s
    r n nr
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l s r n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l C Cr n nr)
    (hf : ContDiffOn ℝ ∞ (r.gr Cr nr) (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U (r.gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U (r.gr Cr nr)) :
    StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l
      (VariableGaugeMean.reconstructState g C s) (VariableGaugeMean.reconstructState gr Cr r) n nr := by
  refine ⟨H.mean, ?_, H.oscillation, H.oscillatoryPressure, H.baseError, H.gaussian, H.aliasError⟩
  have hgr := H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  change ScalarOn _ _ _ (VariableGaugeMean.meanPressure _ _ _ _ _ _ _ _)
    (VariableGaugeMean.meanPressure _ _ _ _ _ _ _ _)
  rw [meanPressure_congr_profile (hab' := g.radial.inner_lt_outer) hg.exponent hg.inner hg.outer
    (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection (r.gr Cr nr)]
  exact ((fun {l : ℝ} hl (P : S ≃L[ℝ] T) k
        {a b d M N u : ℝ} (ha : 0 < a) hab (hd : 0 < d)
        (v w : Plane) (hB : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
        (ell : S → ℝ) ell' {V : Set S} {U : Set T} (hU : IsOpen U)
        (hmap : MapsTo P V U) (hD : ∀ s ∈ V, 0 < ell s)
        (hC : ∀ s ∈ V, ell' (P s) = l * ell s)
        {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
        (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
        (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
        (hp : PhysicalMeanDomain.PeriodicOn U fr)
        (hs : VariableGaugeMean.SupportedGauge a b ell' U fr) ↦ show ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) (u / l)
          (VariableGaugeMean.meanPressure d a b M hab ell v f)
          (VariableGaugeMean.meanPressure d a b N hab ell' w fr) by
        intro z hz
        have hA : ∀ r Y, f (r, (z.2.1, Y)) =
            MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u fr (r, (z.2.1, Y)) := by
          intro r Y
          rw [coverPull_eq l hl.ne' P k]
          exact he _ hz
        rw [meanPressure_fiberLocal d a b M hab ell v _ _ z.2.1 hA z.1 z.2.2, chartEquiv_apply]
        exact (VariableGaugeMean.meanPressure_coverPull hl ha hab hd P.toContinuousLinearMap
            k M N u v w hB ell ell' hU hf hp hs z (hmap hz) (hD _ hz) (hC _ hz))) hl P k ha g.radial.inner_lt_outer hd
      g.radial.radialDirection gr.radial.radialDirection hg.frequency (g.length n) (gr.length nr)
      hU hmap hg.positive hg.length hgr hf hp (by simpa [hg.inner, hg.outer] using hs : VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U (r.gr Cr nr))).reweight (mul_div_cancel_right₀ (c*c) hl.ne' : c * c * l / l = c * c)

/-! ## The retained pressure alias has the residual units -/

theorem fixedPressureAlias_fiberLocal d a b M hab (v : Plane) :
    PhysicalMeanDomain.FiberLocal (S := S) (PressureStream.pressureAlias d a b M hab v) := by
  intro f g s he r Y
  exact PhysicalMeanDomain.physicalAlias_fiberLocal d a b M v _ _ s
    (PhysicalMeanDomain.pressureSource_fiberLocal a b hab f g s he) r Y

theorem pressureAlias_zero_of_nonpositive {a b d} (ha : 0 < a) hab (hd : 0 < d)
    M ell v f
    (z : PressureStream.Lift S) (hl : 0 < ell z.2.1) (hz : z.1 ≤ 0) :
    pressureAlias d a b M hab ell v f z = 0 := by
  by_contra hn
  exact (not_lt_of_ge ((RadialPullback.physicalAlias_supported (mul_pos hl ha)
      (mul_lt_mul_of_pos_left hab hl) hd M ((0 : S), v)
      (VariableGaugeMean.pressureSource a b hab ell f) hn).1.trans hz)) (mul_pos hl ha)

theorem pressureAlias_congr_profile {d a b d' a' b'} {hab} {hab'}
    (hd : d = d') (ha : a = a') (hb : b = b') M ell
    v (f : PressureStream.Lift S → ℝ) :
    pressureAlias d a b M hab ell v f = pressureAlias d' a' b' M hab' ell v f := by
  subst d'
  subst a'
  subst b'
  rfl

/-- Naturality of the actual variable-gauge alias, including all nonpositive
radii where the cutoff makes both sides vanish. -/
theorem pressureAlias_coverPull {l a b d : ℝ} (hl : 0 < l) (ha : 0 < a)
    hab (hd : 0 < d) P k (M N u : ℝ)
    (v w : Plane) (hshift : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
    ell ell' {U} (hU : IsOpen U)
    {f : PressureStream.Lift T → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U f) (hs : VariableGaugeMean.SupportedGauge a b ell' U f)
    (z : PressureStream.Lift S) (hz : P z.2.1 ∈ U) (hzl : 0 < ell z.2.1)
    (hell : ell' (P z.2.1) = l * ell z.2.1) :
    pressureAlias d a b M hab ell v (MeanChartCompatibility.coverPull l P k u f) z =
      u * pressureAlias d a b N hab ell' w f
        (MeanChartCompatibility.chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) := by
  have hA : 0 < ell' (P z.2.1) := by rw [hell]; exact mul_pos hl hzl
  by_cases hr : 0 ≤ z.1
  · let g := PhysicalMeanDomain.freezeSlow (P z.2.1) f
    have ht := MeanChartCompatibility.pressureAlias_coverPull hl (mul_pos hzl ha)
      (mul_lt_mul_of_pos_left hab hzl) hd P k M N u v w hshift (VariableGaugeMean.freezeSlow_contDiff hU hz hf : ContDiff ℝ ∞ g) (show PressureStream.TorusPeriodicLift g by
          intro r s Y j
          exact hp r (P z.2.1) hz Y j) (show RadialAlias.RadiallySupported (l * (ell z.2.1 * a)) (l * (ell z.2.1 * b)) g by
          intro p hne
          have h := hs (p.1, (P z.2.1, p.2.2)) hz hne
          rw [hell] at h
          simp [mul_assoc] at h
          exact h) z hr
    rw [pressureAlias_eq_fixed hab d M ell v _ z hzl,
      pressureAlias_eq_fixed hab d N ell' w f _ hA]
    change _ = u * PressureStream.pressureAlias d (l * (ell z.2.1 * a))
      (l * (ell z.2.1 * b)) N _ w g
        (MeanChartCompatibility.chartLinear l (P.prodMap (TemporalMeanUpdate.coverMap k)) z) at ht
    rw [(fixedPressureAlias_fiberLocal d _ _ M _ v
        (MeanChartCompatibility.coverPull l P k u g) (MeanChartCompatibility.coverPull l P k u f)
        z.2.1 (fun _ _ => rfl) z.1 z.2.2 : PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hzl) v (MeanChartCompatibility.coverPull l P k u g) z =
      PressureStream.pressureAlias d (ell z.2.1 * a) (ell z.2.1 * b) M
        (mul_lt_mul_of_pos_left hab hzl) v (MeanChartCompatibility.coverPull l P k u f) z)] at ht
    rw [pressureAlias_congr_endpoints (hab' := mul_lt_mul_of_pos_left hab hA) (show l * (ell z.2.1 * a) = ell' (P z.2.1) * a by rw [hell]; ring) (show l * (ell z.2.1 * b) = ell' (P z.2.1) * b by rw [hell]; ring)] at ht
    exact ht.trans (congrArg (fun t => u * t)
      (fixedPressureAlias_fiberLocal d (ell' (P z.2.1) * a)
        (ell' (P z.2.1) * b) N (mul_lt_mul_of_pos_left hab hA) w g f (P z.2.1) (fun r Y ↦ (rfl : g (r, (P z.2.1, Y)) = f (r, (P z.2.1, Y))))
        (l * z.1) (TemporalMeanUpdate.coverMap k z.2.2)))
  · have hzr : z.1 ≤ 0 := (lt_of_not_ge hr).le
    rw [pressureAlias_zero_of_nonpositive ha hab hd M ell v _ z hzl hzr,
      pressureAlias_zero_of_nonpositive ha hab hd N ell' w f _ hA
        (mul_nonpos_of_nonneg_of_nonpos hl.le hzr), mul_zero]

theorem pressureAliasState_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) k
    {V} {U} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    g gr
    C
    Cr
    s
    r n nr
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hg : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l s r n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) c l C Cr n nr)
    (hf : ContDiffOn ℝ ∞ (r.gr Cr nr) (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U (r.gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U (r.gr Cr nr)) :
    ∀ z ∈ PhysicalMeanDomain.slowDomain V, ∀ theta i,
      VariableGaugeMean.pressureAliasState g C s n (z, theta) i =
        (c*c*l) * VariableGaugeMean.pressureAliasState gr Cr r nr
          (chartEquiv l hl.ne' P k z, theta) i := by
  intro z hz theta i
  have he := ((fun {l : ℝ} hl (P : S ≃L[ℝ] T) k
        {a b d M N u : ℝ} (ha : 0 < a) hab (hd : 0 < d)
        (v w : Plane) (hA : M • TemporalMeanUpdate.coverMap k v = (N * l ^ d) • w)
        (ell : S → ℝ) ell' {V : Set S} {U : Set T} (hU : IsOpen U)
        (hmap : MapsTo P V U) (hC : ∀ s ∈ V, 0 < ell s)
        (hB : ∀ s ∈ V, ell' (P s) = l * ell s)
        {f : PressureStream.Lift S → ℝ} {fr : PressureStream.Lift T → ℝ}
        (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u f fr)
        (hf : ContDiffOn ℝ ∞ fr (PhysicalMeanDomain.slowDomain U))
        (hp : PhysicalMeanDomain.PeriodicOn U fr)
        (hs : VariableGaugeMean.SupportedGauge a b ell' U fr) ↦ show ScalarOn (PhysicalMeanDomain.slowDomain V) (chartEquiv l hl.ne' P k) u
          (pressureAlias d a b M hab ell v f) (pressureAlias d a b N hab ell' w fr) by
        intro z hz
        rw [(show PhysicalMeanDomain.FiberLocal (pressureAlias d a b M hab ell v) by
            intro f g s he r Y
            exact PhysicalMeanDomain.physicalAlias_fiberLocal d (ell s * a) (ell s * b) M v _ _ s
              (pressureSource_fiberLocal a b hab ell f g s he) r Y) _ _ z.2.1 (show ∀ r Y, f (r, (z.2.1, Y)) =
            MeanChartCompatibility.coverPull l P.toContinuousLinearMap k u fr (r, (z.2.1, Y)) by
                  intro r Y
                  rw [coverPull_eq l hl.ne' P k]
                  exact he _ hz) z.1 z.2.2]
        rw [chartEquiv_apply]
        exact (pressureAlias_coverPull hl ha hab hd P.toContinuousLinearMap
            k M N u v w hA ell ell' hU hf hp hs z (hmap hz) (hC _ hz) (hB _ hz))) hl P k ha g.radial.inner_lt_outer hd
      g.radial.radialDirection gr.radial.radialDirection hg.frequency (g.length n) (gr.length nr)
      hU hmap hg.positive hg.length (H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne') hf hp (show VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U (r.gr Cr nr) by simpa [hg.inner, hg.outer] using hs)) z hz
  rw [← (pressureAlias_congr_profile (hab := gr.radial.inner_lt_outer) (hab' := g.radial.inner_lt_outer)
      hg.exponent hg.inner hg.outer (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection (r.gr Cr nr))] at he
  fin_cases i
  · change -pressureAlias _ _ _ _ _ _ _ _ z = (c*c*l) * -pressureAlias _ _ _ _ _ _ _ _ _
    rw [he]
    ring
  · change (0 : ℝ) = (c*c*l) * 0
    simp
  · change (0 : ℝ) = (c*c*l) * 0
    simp

/-! ## The actual similarity gauge in two bands -/

noncomputable def bandScale (n m : ℕ) : ℝ :=
  (ChartScales.Q n / ChartScales.Q m) ^ (1 / 2 : ℝ)

theorem bandScale_pos n m : 0 < bandScale n m :=
  rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _

noncomputable def bandVelocityScale (h : ℝ) (n m : ℕ) : ℝ :=
  (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.A h

/-- The slow coordinates are ordered `(T,Z)`, as in the moving mean gauge. -/
noncomputable def bandSlowEquiv (h : ℝ) (n m : ℕ) : Plane ≃L[ℝ] Plane :=
  (scalarEquiv ℝ (ChartScales.Q n / ChartScales.Q m)
    (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).ne').prodCongr
  (scalarEquiv ℝ
    ((ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h)
    (rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne')

@[simp] theorem bandSlowEquiv_apply h n m s :
    bandSlowEquiv h n m s =
      ((ChartScales.Q n / ChartScales.Q m) * s.1,
        (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2) := rfl

noncomputable def bandChartEquiv (h : ℝ) (n m k : ℕ) : PressureStream.Lift Plane ≃L[ℝ] PressureStream.Lift Plane :=
  chartEquiv (bandScale n m) (bandScale_pos n m).ne' (bandSlowEquiv h n m) k

@[simp] theorem bandChartEquiv_apply h n m k z :
    bandChartEquiv h n m k z =
      (bandScale n m * z.1, (bandSlowEquiv h n m z.2.1, TemporalMeanUpdate.coverMap k z.2.2)) :=
  chartEquiv_apply _ _ _ _ _

theorem qLength_bandSlowEquiv {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    n m {s} (hs : 0 < s.1) :
    VariableGaugeMean.qLength (2*h) (bandSlowEquiv h n m s) =
      bandScale n m * VariableGaugeMean.qLength (2*h) s := by
  change sqrt (SimilarityCoordinates.coordinateQ (2*h)
      ((ChartScales.Q n / ChartScales.Q m) * s.1,
        (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * s.2)) = _
  rw [SimilarityHomogeneity.coordinateQ_scale_h hh hh1
    (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) hs,
    sqrt_mul (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).le]
  rw [sqrt_eq_rpow]
  rfl

theorem radialFrequency_band_transport h d M n m k i ir (hi : i + k = ir) :
    MeanChartCompatibility.radialFrequency h n i d M * ChartScales.Lambda ^ k =
      MeanChartCompatibility.radialFrequency h m ir d M * bandScale n m ^ d := by
  rw [MeanChartCompatibility.radialFrequency, MeanChartCompatibility.radialFrequency, (show bandScale n m ^ d = ChartScales.Q n ^ (d / 2) / ChartScales.Q m ^ (d / 2) by
      unfold bandScale
      rw [← rpow_mul (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)).le]
      rw [show (1 / 2 : ℝ) * d = d / 2 by ring]
      exact div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le (d / 2)), ← hi, pow_add]
  field_simp [(rpow_pos_of_pos (ChartScales.Q_pos m) (d / 2)).ne']

/-- The similarity gauge satisfies all primitive transport laws with the
actual band scales and actual common-index gap. -/
theorem similarityGaugeOn {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    d a b M hab index n m k
    (hi : index n + k = index m) {V} (hV : ∀ s ∈ V, 0 < s.1) :
    GaugeOn V (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k
      (VariableGaugeMean.similarityGauge h d a b M hab index)
      (VariableGaugeMean.similarityGauge h d a b M hab index) n m := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro s hs
    exact VariableGaugeMean.qLength_pos (by linarith) (by linarith) (hV s hs)
  · intro s hs
    exact qLength_bandSlowEquiv hh hh1 n m (hV s hs)
  · change MeanChartCompatibility.radialFrequency h n (index n) d M •
      TemporalMeanUpdate.coverMap k (TorusInverse.vector .radial) =
      (MeanChartCompatibility.radialFrequency h m (index m) d M * bandScale n m ^ d) •
        TorusInverse.vector .radial
    rw [MeanChartCompatibility.coverMap_radial, smul_smul,
      radialFrequency_band_transport h d M n m k (index n) (index m) hi]

theorem bandScale_eq_ratioPower n m :
    bandScale n m = PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) (1/2) :=
  div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le _

theorem bandVelocityScale_eq_ratioPower h n m :
    bandVelocityScale h n m =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) (CoordinateAlgebra.A h) :=
  div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le _

/-! ## Actual support, on the same moving shell -/

end

end NavierStokes.GaugeStateCoherence
