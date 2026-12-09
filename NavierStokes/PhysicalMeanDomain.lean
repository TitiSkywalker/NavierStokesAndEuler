module

public import NavierStokes.TemporalMeanUpdate
public import NavierStokes.MeanIncrementBounds
public import NavierStokes.MeanRankUpdate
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
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Real

@[expose] public section

/-!
# Mean reconstruction on an open slow domain

Radial transport and torus integration preserve the slow parameter.  The
operators in this file are the actual operators from `PressureStream` and
`TemporalMeanUpdate`, restricted to an open slow domain.  Cutoffs are used only
to prove local smoothness and equality of germs; none of their derivatives
enters the uniform estimates.
-/

noncomputable section

namespace NavierStokes.PhysicalMeanDomain

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses WeightedRadialPrimitive


variable {S V : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All radii and torus variables, with only the slow parameter restricted. -/
noncomputable def slowDomain (U : Set S) : Set (PressureStream.Lift S) :=
  {p | p.2.1 ∈ U}

omit [NormedSpace ℝ S] in
theorem slowDomain_open {U : Set S} (hU : IsOpen U) : IsOpen (slowDomain U) :=
  hU.preimage (continuous_fst.comp continuous_snd)

noncomputable def stripDomain (a b : ℝ) (U : Set S) : Set (PressureStream.Lift S) :=
  {p | p.1 ∈ Ioo a b ∧ p.2.1 ∈ U}

omit [NormedSpace ℝ S] in
theorem stripDomain_open a b {U : Set S} (hU : IsOpen U) :
    IsOpen (stripDomain a b U) :=
  (isOpen_Ioo.preimage continuous_fst).inter (slowDomain_open hU)

/-- Restriction changes only the domain, leaving all weights and band scales. -/
noncomputable def localStripData (a b cL cR : ℝ) (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) (ε L : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (U : Set S) (hU : IsOpen U) : StripData (PressureStream.Lift S) :=
  { logStripData a b cL cR ha hcL hcR ε L hε hεone hL with
    domain := stripDomain a b U
    isOpen_domain := stripDomain_open a b hU
    delta_pos := fun _ hp => delta_pos (logPosition_mem ha hp.1)
    zeta_smooth := (logStripData a b cL cR ha hcL hcR ε L hε hεone hL).zeta_smooth.mono
      (fun _ hp => hp.1)
    zeta_nonneg := fun _ hp => (zeta_pos cL cR (logPosition_mem ha hp.1)).le }

theorem localStrip_majorant_eq
    {a b cL cR} ha hcL hcR
    ε L hε hεone hL
    U hU α C k n (p : PressureStream.Lift S)
    (hp : p.1 ∈ Ioo a b) :
    majorant (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU)
      (fun _ x => (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU).zeta x)
      α C k n p = (C * ε n ^ α * L n ^ k) * logWeight cL cR a b k p.1 :=
  logStrip_majorant_eq ha hcL hcR ε L hε hεone hL α C k n p hp

/-- Radial support is required only at slow parameters where the source is used. -/
noncomputable def SupportedOn (a b : ℝ) (U : Set S) (f : PressureStream.Lift S → V) : Prop :=
  ∀ p, p.2.1 ∈ U → f p ≠ 0 → p.1 ∈ Icc a b

noncomputable def PeriodicOn (U : Set S) (f : PressureStream.Lift S → ℝ) : Prop :=
  ∀ r s, s ∈ U → FourierAlias.TorusPeriodic (fun Y => f (r, (s, Y)))

/-- The germ of a source on one entire slow fiber, including a slow neighborhood. -/
noncomputable def FiberGerm (s : S) (f g : PressureStream.Lift S → V) : Prop :=
  ∀ᶠ t in 𝓝 s, ∀ r Y, f (r, (t, Y)) = g (r, (t, Y))

omit [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem FiberGerm.eventuallyEq {s} {f g : PressureStream.Lift S → V}
  (h : FiberGerm s f g) r Y :
    f =ᶠ[𝓝 (r, (s, Y))] g := by
  filter_upwards [(continuous_snd.fst.continuousAt : Tendsto (fun p => p.2.1) (𝓝 (r, (s, Y))) (𝓝 s)).eventually h] with p hp
  exact hp p.1 p.2.2

theorem FiberGerm.jet_eq {s} {f g : PressureStream.Lift S → V}
    (h : FiberGerm s f g) j r Y :
    iteratedFDeriv ℝ j f (r, (s, Y)) = iteratedFDeriv ℝ j g (r, (s, Y)) :=
  by
    have he := h.eventuallyEq r Y
    simpa [iteratedFDerivWithin_univ] using (show f =ᶠ[𝓝[univ] (r, (s, Y))] g by simpa [nhdsWithin_univ] using he).iteratedFDerivWithin_eq he.self_of_nhds j

/-- An auxiliary localization, used only for germs. -/
noncomputable def localize (c : S → ℝ) (f : PressureStream.Lift S → V) (p : PressureStream.Lift S) : V :=
  c p.2.1 • f p

theorem localize_smooth {U} (hU : IsOpen U) {c}
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ U) {f : PressureStream.Lift S → V}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) : ContDiff ℝ ∞ (localize c f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2.1 ∈ tsupport c
  · exact ((hc.comp (contDiff_fst.comp contDiff_snd)).contDiffAt).smul
      (hf.contDiffAt ((slowDomain_open hU).mem_nhds (hcs hp)))
  · have hz : c =ᶠ[𝓝 p.2.1] 0 := (notMem_tsupport_iff_eventuallyEq.1 hp)
    exact contDiffAt_const.congr_of_eventuallyEq (show localize c f =ᶠ[𝓝 p] fun _ => 0 by
        filter_upwards [(continuous_snd.fst.continuousAt : Tendsto (fun q => q.2.1) (𝓝 p) (𝓝 p.2.1)).eventually hz] with q hq
        simp [localize, hq, Pi.zero_apply, zero_smul])

omit [NormedSpace ℝ S] in
theorem localize_supported {a b} {U} {c}
    (hcs : tsupport c ⊆ U) {f : PressureStream.Lift S → V} (hs : SupportedOn a b U f) :
    RadialAlias.RadiallySupported a b (localize c f) := by
  intro p hp
  exact hs p (hcs (subset_tsupport c (show c p.2.1 ≠ 0 by intro hz; exact hp (by simp [localize, hz])))) (show f p ≠ 0 by intro hz; exact hp (by simp [localize, hz]))

omit [NormedSpace ℝ S] in
theorem localize_periodic {U} {c}
    (hcs : tsupport c ⊆ U) {f : PressureStream.Lift S → ℝ} (hp : PeriodicOn U f) :
    PressureStream.TorusPeriodicLift (localize c f) := by
  intro r s Y k
  by_cases hc : c s = 0
  · simp [localize, hc]
  · simp [localize, hp r s (hcs (subset_tsupport c hc)) Y k]

theorem exists_fiber_localization [FiniteDimensional ℝ S]
    {U} (hU : IsOpen U) {s} (hs : s ∈ U) {f : PressureStream.Lift S → V}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) :
    ∃ c, ContDiff ℝ ∞ c ∧ tsupport c ⊆ U ∧
      ContDiff ℝ ∞ (localize c f) ∧ FiberGerm s (localize c f) f := by
  obtain ⟨ρ, hρ, hA⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hs)
  let c : ContDiffBump s :=
    { rIn := ρ / 4, rOut := ρ / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  have hcs : tsupport c ⊆ U := by
    rw [c.tsupport_eq]
    intro t ht
    exact hA ((Metric.closedBall_subset_ball (by dsimp [c]; linarith)) ht)
  refine ⟨c, c.contDiff, hcs, localize_smooth hU c.contDiff hcs hf, ?_⟩
  filter_upwards [c.eventuallyEq_one] with t ht
  intro r Y
  simp [localize, ht, Pi.one_apply, one_smul]

/-- Freezing the slow parameter never changes a radial transport integral on
that fiber.  It does not freeze any jet appearing in the integrand. -/
noncomputable def freezeSlow (s : S) (f : PressureStream.Lift S → V) (p : PressureStream.Lift S) : V :=
  f (p.1, (s, p.2.2))

omit [NormedSpace ℝ S] [NormedSpace ℝ V] in
theorem freezeSlow_continuous {f : PressureStream.Lift S → V} (hf : Continuous f) s :
    Continuous (freezeSlow s f) :=
  hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℝ V] in
theorem freezeSlow_supported {a b} {f : PressureStream.Lift S → V}
    (hs : RadialAlias.RadiallySupported a b f) s :
    RadialAlias.RadiallySupported a b (freezeSlow s f) := by
  intro p hp
  exact @hs (p.1, (s, p.2.2)) (hp : (p.1, (s, p.2.2)) ∈ support f)

attribute [local simp] TransportPrimitive.shift

attribute [local simp] freezeSlow

theorem pastIntegral_freeze M v (f : PressureStream.Lift S → V)
    (p : PressureStream.Lift S) :
    TransportPrimitive.pastIntegral M (0, v) (freezeSlow p.2.1 f) p = TransportPrimitive.pastIntegral M (0, v) f p := by
  rcases p with ⟨r, s, Y⟩
  simp [TransportPrimitive.pastIntegral]

attribute [local simp] TransportPrimitive.totalIntegral

theorem totalIntegral_freeze M v (f : PressureStream.Lift S → V)
    (p : PressureStream.Lift S) :
    TransportPrimitive.totalIntegral M (0, v) (freezeSlow p.2.1 f) p = TransportPrimitive.totalIntegral M (0, v) f p := by
  rcases p with ⟨r, s, Y⟩
  simp

theorem futureIntegral_freeze M v (f : PressureStream.Lift S → V)
    (p : PressureStream.Lift S) :
    TransportPrimitive.futureIntegral M (0, v) (freezeSlow p.2.1 f) p = TransportPrimitive.futureIntegral M (0, v) f p := by
  rcases p with ⟨r, s, Y⟩
  simp [TransportPrimitive.futureIntegral]

/-! ## Weighted estimates on one slow fiber -/

theorem transport_past_left_fiber {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) k :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane)
      (f : PressureStream.Lift S → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b →
      (∀ X ∈ Ioo a b, ∀ Y,
        ‖f (X, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b k X) →
      logPosition a z.1 ≤ logLength a b / 2 →
      ‖TransportPrimitive.pastIntegral M (0, v) f z‖ ≤
        K * A * logWeight cL cR a b k z.1 := by
  obtain ⟨K, hK, hb⟩ := transport_past_left_uniform (E := S × PressureStream.Plane)
    (V := V) ha hab hcL hcR k
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA z hz hB hh
  have he := hb M (0, v) (freezeSlow z.2.1 f) (freezeSlow_continuous hf _)
    (freezeSlow_supported hs _) A hA (fun X hX Y => hB X hX Y.2) z hz hh
  simpa [pastIntegral_freeze] using he

theorem transport_future_right_fiber {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) k :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane)
      (f : PressureStream.Lift S → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b →
      (∀ X ∈ Ioo a b, ∀ Y,
        ‖f (X, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b k X) →
      logLength a b / 2 ≤ logPosition a z.1 →
      ‖TransportPrimitive.futureIntegral M (0, v) f z‖ ≤
        K * A * logWeight cL cR a b k z.1 := by
  obtain ⟨K, hK, hb⟩ := transport_future_right_uniform (E := S × PressureStream.Plane)
    (V := V) ha hab hcL hcR k
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA z hz hB hh
  simpa [futureIntegral_freeze] using (hb M (0, v) (freezeSlow z.2.1 f) (freezeSlow_continuous hf _)
      (freezeSlow_supported hs _) A hA (fun X hX Y => hB X hX Y.2) z hz hh)

theorem transport_mass_fiber {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) k :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane)
      (f : PressureStream.Lift S → V), Continuous f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b →
      (∀ X ∈ Ioo a b, ∀ Y,
        ‖f (X, (z.2.1, Y))‖ ≤ A * logWeight cL cR a b k X) →
      ‖TransportPrimitive.pastIntegral M (0, v) f z‖ ≤ K * A ∧
      ‖TransportPrimitive.totalIntegral M (0, v) f z‖ ≤ K * A := by
  obtain ⟨K, hK, hb⟩ := transport_mass_uniform (E := S × PressureStream.Plane)
    (V := V) ha hab hcL hcR k
  refine ⟨K, hK, ?_⟩
  intro M v f hf hs A hA z hz hB
  simpa only [pastIntegral_freeze, totalIntegral_freeze] using (hb M (0, v) (freezeSlow z.2.1 f) (freezeSlow_continuous hf _)
      (freezeSlow_supported hs _) A hA (fun X hX Y => hB X hX Y.2) z hz)

variable [CompleteSpace V]

theorem transport_compact_finiteJets_fiber
    {a b c d cL cR} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hcL : 0 < cL) (hcR : 0 < cR) p m χ
    (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ X, X ≤ c → χ X = 0) (hright : ∀ X, d ≤ X → χ X = 1) :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift S → V), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A → ∀ s,
      (∀ j, j ≤ m → ∀ X ∈ Ioo a b, ∀ Y,
        ‖iteratedFDeriv ℝ j f (X, (s, Y))‖ ≤ A * logWeight cL cR a b p X) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b → z.2.1 = s → ∀ j, j ≤ m →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.compactIntegral χ M (0, v) f) z‖ ≤
          K * A * logWeight cL cR a b p z.1 := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  obtain ⟨ρ, hρ, hρL, hl, hr⟩ := exists_log_plateau_width ha hac hcd hdb χ hleft hright
  obtain ⟨d₀, hd₀, hF⟩ := middle_weight_lower_bound
    (L := logLength a b) hcL hcR (half_pos hρ)
  obtain ⟨B, hB, hG⟩ := cutoff_finiteJet_bound (E := S × PressureStream.Plane) a b χ hχ m
  choose KL hKL hbL using fun j : Fin (m + 1) =>
    transport_past_left_fiber (S := S)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => PressureStream.Lift S) V)
      ha hab hcL hcR p
  choose KR hKR hbR using fun j : Fin (m + 1) =>
    transport_future_right_fiber (S := S)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => PressureStream.Lift S) V)
      ha hab hcL hcR p
  choose DS hDS hbD using fun j : Fin (m + 1) =>
    transport_mass_fiber (S := S)
      (V := ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => PressureStream.Lift S) V)
      ha hab hcL hcR p
  let L := ∑ j, KL j
  let R := ∑ j, KR j
  let D := ∑ j, DS j
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => hKL j)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun j _ => hKR j)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => hDS j)
  have hDD (j : Fin (m + 1)) : DS j ≤ D := Finset.single_le_sum (fun k _ => hDS k) (Finset.mem_univ j)
  let KM := D * (1 + (2 : ℝ) ^ m * B) / d₀
  have hKM : 0 ≤ KM := div_nonneg (mul_nonneg hD (by positivity)) hd₀.le
  let K := L + R + KM
  have hLK : L ≤ K := by dsimp [K]; linarith
  have hRK : R ≤ K := by dsimp [K]; linarith
  refine ⟨K, hL.trans hLK, ?_⟩
  intro M v f hf hs A hA s hC z hz hzs j hj
  subst s
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hE (i : ℕ) (hi : i ≤ m) :
      ‖TransportPrimitive.pastIntegral M (0, v) (iteratedFDeriv ℝ i f) z‖ ≤ D * A ∧
      ‖TransportPrimitive.totalIntegral M (0, v) (iteratedFDeriv ℝ i f) z‖ ≤ D * A := by
    let i' : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have h := hbD i' M v (iteratedFDeriv ℝ i f)
      (TransportPrimitive.iteratedFDeriv_contDiff hf i).continuous
      (TransportPrimitive.iteratedFDeriv_supported hs i) A hA z hz (hC i hi)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (hDD i') hA),
      h.2.trans (mul_le_mul_of_nonneg_right (hDD i') hA)⟩
  have hw : 0 ≤ logWeight cL cR a b p z.1 :=
    (weight_pos cL cR p (logPosition_mem ha hz)).le
  by_cases hzl : logPosition a z.1 ≤ ρ / 2
  · rw [compact_jet_eq_past_on_left ha hl z (ha.trans hz.1) (by linarith) j,
      TransportPrimitive.iteratedFDeriv_pastIntegral hf hs]
    exact (hbL j' M v (iteratedFDeriv ℝ j f)
        (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous
        (TransportPrimitive.iteratedFDeriv_supported hs j) A hA z hz (hC j hj) (by linarith)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (((fun j ↦ ((Finset.single_le_sum (fun k _ => hKL k) (Finset.mem_univ j)) : KL j ≤ L)) j').trans hLK) hA) hw)
  · by_cases hzr : logLength a b - ρ / 2 ≤ logPosition a z.1
    · rw [compact_jet_eq_neg_future_on_right ha hf.continuous hs hr z (ha.trans hz.1) (by linarith) j,
        norm_neg, TransportPrimitive.iteratedFDeriv_futureIntegral hf hs]
      exact (hbR j' M v (iteratedFDeriv ℝ j f)
          (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous
          (TransportPrimitive.iteratedFDeriv_supported hs j) A hA z hz (hC j hj) (by linarith)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (((fun j ↦ ((Finset.single_le_sum (fun k _ => hKR k) (Finset.mem_univ j)) : KR j ≤ R)) j').trans hRK) hA) hw)
    · have hwm : d₀ ≤ logWeight cL cR a b p z.1 :=
        hF p (logPosition a z.1) ⟨le_of_not_ge hzl, le_of_not_ge hzr⟩
      calc
        _ ≤ ‖TransportPrimitive.pastIntegral M (0, v) (iteratedFDeriv ℝ j f) z‖ +
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y => χ y.1) z‖ *
              ‖TransportPrimitive.totalIntegral M (0, v) (iteratedFDeriv ℝ (j - i) f) z‖ :=
          TransportPrimitive.iteratedFDeriv_compactIntegral_norm_le hχ hf hs j z
        _ ≤ D * A + (2 : ℝ) ^ j * B * (D * A) := add_le_add (hE j hj).1 (show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun y => χ y.1) z‖ *
          ‖TransportPrimitive.totalIntegral M (0, v) (iteratedFDeriv ℝ (j - i) f) z‖) ≤
          (2 : ℝ) ^ j * B * (D * A) by
            calc
              _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * (D * A) := by
                apply Finset.sum_le_sum
                intro i hi
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (hG i ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans hj : i ≤ m) z ⟨hz.1.le, hz.2.le⟩) (Nat.cast_nonneg _))
                  (hE (j - i) ((Nat.sub_le j i).trans hj)).2 (norm_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _) hB)
              _ = (2 : ℝ) ^ j * B * (D * A) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]
                congr 2
                exact_mod_cast Nat.sum_range_choose j)
        _ ≤ D * A + (2 : ℝ) ^ m * B * (D * A) := add_le_add_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) hB)
              (mul_nonneg hD hA)) _
        _ = (D * (1 + (2 : ℝ) ^ m * B)) * A := by ring
        _ = KM * A * d₀ := by dsimp [KM]; field_simp
        _ ≤ KM * A * logWeight cL cR a b p z.1 :=
          mul_le_mul_of_nonneg_left hwm (mul_nonneg hKM hA)
        _ ≤ K * A * logWeight cL cR a b p z.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : KM ≤ K) hA) hw

theorem canonical_transport_finiteJets_fiber
    {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) p m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (f : PressureStream.Lift S → V), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported a b f → ∀ A, 0 ≤ A → ∀ s,
      (∀ j, j ≤ m → ∀ X ∈ Ioo a b, ∀ Y,
        ‖iteratedFDeriv ℝ j f (X, (s, Y))‖ ≤ A * logWeight cL cR a b p X) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b → z.2.1 = s → ∀ j, j ≤ m →
        ‖iteratedFDeriv ℝ j
          (TransportPrimitive.compactIntegral (TransportPrimitive.interiorCutoff a b) M (0, v) f) z‖ ≤
          K * A * logWeight cL cR a b p z.1 := transport_compact_finiteJets_fiber (S := S) (V := V) ha
    (c := (2 * a + b) / 3) (d := (a + 2 * b) / 3)
    (by linarith) (by linarith) (by linarith) hcL hcR p m
    (TransportPrimitive.interiorCutoff a b) (TransportPrimitive.interiorCutoff_contDiff a b)
    (fun X hX => TransportPrimitive.interiorCutoff_zero hab hX)
    (fun X hX => TransportPrimitive.interiorCutoff_one hab hX)


open RadialPullback

omit [CompleteSpace V] in
theorem normalizeSource_finiteJets_fiber {a b d}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) cL cR p m :
    ∃ K, 0 ≤ K ∧ ∀ (g : PressureStream.Lift S → V), ContDiff ℝ ∞ g → ∀ A, 0 ≤ A → ∀ s,
      (∀ j, j ≤ m → ∀ R ∈ Ioo a b, ∀ Y,
        ‖iteratedFDeriv ℝ j g (R, (s, Y))‖ ≤ A * logWeight cL cR a b p R) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo (a ^ d) (b ^ d) → z.2.1 = s → ∀ j, j ≤ m →
        ‖iteratedFDeriv ℝ j (normalizeSource d a g) z‖ ≤
          K * A * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p z.1 := by
  obtain ⟨KC, hKC, hbC⟩ := radial_comp_finiteJets_uniform (E := S × PressureStream.Plane) (V := V)
    (a ^ d) (b ^ d) (inverseChart_contDiff ha d) m
  obtain ⟨KM, hKM, hbM⟩ := radial_multiplier_finiteJets_uniform (E := S × PressureStream.Plane) (V := V)
    (a ^ d) (b ^ d) (sourceMultiplier_contDiff ha hd) m
  let Q := ((min 1 d⁻¹) ^ p)⁻¹
  refine ⟨KM * KC * Q, mul_nonneg (mul_nonneg hKM hKC) ((inv_pos.2 (pow_pos (lt_min zero_lt_one (inv_pos.2 hd)) p)).le : 0 ≤ Q), ?_⟩
  intro g hg A hA s hC z hz hzs j hj
  subst s
  have hr := inverseChart_mem ha hab hd hz
  have hw : 0 ≤ logWeight cL cR a b p (inverseChart d a z.1) :=
    (weight_pos cL cR p (logPosition_mem ha hr)).le
  have hD := hbM (g ∘ liftChart (inverseChart d a))
    (hg.comp (liftChart_contDiff (inverseChart_contDiff ha d))) z ⟨hz.1.le, hz.2.le⟩
    (KC * (A * logWeight cL cR a b p (inverseChart d a z.1)))
    (mul_nonneg hKC (mul_nonneg hA hw)) (fun i hi ↦ ((hbC g hg z ⟨hz.1.le, hz.2.le⟩ _ (mul_nonneg hA hw)
        (fun k hk => hC k hk _ hr z.2.2) i hi) : ‖iteratedFDeriv ℝ i (g ∘ liftChart (inverseChart d a)) z‖ ≤
        KC * (A * logWeight cL cR a b p (inverseChart d a z.1)))) j hj
  change ‖iteratedFDeriv ℝ j (normalizeSource d a g) z‖ ≤
    KM * (KC * (A * logWeight cL cR a b p (inverseChart d a z.1))) at hD
  have hB := logWeight_power_reverse ha hd hr cL cR p
  rw [inverseChart_rpow ha hd hz.1.le] at hB
  calc
    _ ≤ KM * (KC * (A * logWeight cL cR a b p (inverseChart d a z.1))) := hD
    _ ≤ KM * (KC * (A * (Q * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p z.1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hB hA) hKC) hKM
    _ = (KM * KC * Q) * A * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p z.1 := by ring


/-- The complete physical inverse preserves the original exponential weight
and the same finite inverse-edge degree. All constants precede the arbitrary
transport shift, source, amplitude, and evaluation point. -/
theorem physicalCompact_finiteJets_fiber {a b d cL cR}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcL : 0 < cL) (hcR : 0 < cR) p m :
    ∃ K, 0 ≤ K ∧ ∀ (M : ℝ) (v : PressureStream.Plane) (g : PressureStream.Lift S → V), ContDiff ℝ ∞ g →
      RadialAlias.RadiallySupported a b g → ∀ A, 0 ≤ A → ∀ s,
      (∀ j, j ≤ m → ∀ R ∈ Ioo a b, ∀ Y,
        ‖iteratedFDeriv ℝ j g (R, (s, Y))‖ ≤ A * logWeight cL cR a b p R) →
      ∀ z : PressureStream.Lift S, z.1 ∈ Ioo a b → z.2.1 = s → ∀ j, j ≤ m →
        ‖iteratedFDeriv ℝ j (physicalCompact d a b M (0, v) g) z‖ ≤
          K * A * logWeight cL cR a b p z.1 := by
  have haU : 0 < a ^ d := rpow_pos_of_pos ha d
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_finiteJets_fiber (S := S) (V := V) ha hab hd cL cR p m
  obtain ⟨KT, hKT, hbT⟩ := canonical_transport_finiteJets_fiber (S := S) (V := V) haU (rpow_lt_rpow ha.le hab hd : a ^ d < b ^ d) (mul_pos (sq_pos_of_pos hd) hcL : 0 < d ^ 2 * cL) (mul_pos (sq_pos_of_pos hd) hcR : 0 < d ^ 2 * cR) p m
  obtain ⟨KP, hKP, hbP⟩ := radial_comp_finiteJets_uniform (E := S × PressureStream.Plane) (V := V) a b
    (powerChart_contDiff ha d) m
  let Q := ((min 1 d) ^ p)⁻¹
  refine ⟨KP * KT * KN * Q, mul_nonneg (mul_nonneg (mul_nonneg hKP hKT) hKN) ((inv_pos.2 (pow_pos (lt_min zero_lt_one hd) p)).le : 0 ≤ Q), ?_⟩
  intro M v g hg hs A hA s hB z hz hzs j hj
  subst s
  have hnf := normalizeSource_contDiff ha hd hg
  have hns := normalizeSource_supported ha hab hd hs
  let F := TransportPrimitive.compactIntegral (TransportPrimitive.interiorCutoff (a ^ d) (b ^ d))
    M (0, v) (normalizeSource d a g)
  have hU := powerChart_mem ha hd hz
  have ht (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i F (liftChart (powerChart d a) z)‖ ≤
        KT * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (powerChart d a z.1) :=
    hbT M v _ hnf hns (KN * A) (mul_nonneg hKN hA) z.2.1 (fun i hi U hU Y => hbN g hg A hA z.2.1 hB (U, (z.2.1, Y)) hU rfl i hi : ∀ i, i ≤ m → ∀ U ∈ Ioo (a ^ d) (b ^ d), ∀ Y,
      ‖iteratedFDeriv ℝ i (normalizeSource d a g) (U, (z.2.1, Y))‖ ≤
        (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p U)
      (liftChart (powerChart d a) z) hU rfl i hi
  have hp := hbP F (TransportPrimitive.compactIntegral_contDiff
      (TransportPrimitive.interiorCutoff_contDiff _ _) hnf hns : ContDiff ℝ ∞ F) z ⟨hz.1.le, hz.2.le⟩
    (KT * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (powerChart d a z.1))
    (mul_nonneg (mul_nonneg hKT (mul_nonneg hKN hA)) ((weight_pos _ _ p (logPosition_mem haU hU)).le : 0 ≤ logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (powerChart d a z.1))) ht j hj
  change ‖iteratedFDeriv ℝ j (physicalCompact d a b M (0, v) g) z‖ ≤
    KP * (KT * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (powerChart d a z.1)) at hp
  rw [powerChart_eq ha (show a / 2 ≤ z.1 by linarith [hz.1]) d] at hp
  calc
    _ ≤ KP * (KT * (KN * A) * logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (z.1 ^ d)) := hp
    _ ≤ KP * (KT * (KN * A) * (Q * logWeight cL cR a b p z.1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (logWeight_power_forward ha hd hz cL cR p) (mul_nonneg hKT (mul_nonneg hKN hA))) hKP
    _ = (KP * KT * KN * Q) * A * logWeight cL cR a b p z.1 := by ring


/-! ## The actual operators preserve slow fibers and their germs -/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def FiberLocal
    (T : (PressureStream.Lift S → V) → PressureStream.Lift S → W) : Prop :=
  ∀ (f g : PressureStream.Lift S → V) (s : S),
    (∀ r Y, f (r, (s, Y)) = g (r, (s, Y))) →
    ∀ r Y, T f (r, (s, Y)) = T g (r, (s, Y))

omit [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem FiberLocal.germ
    {T : (PressureStream.Lift S → V) → PressureStream.Lift S → W}
    (hT : FiberLocal T) {s} {f g}
    (he : FiberGerm s f g) : FiberGerm s (T f) (T g) := by
  filter_upwards [he] with t ht
  exact hT f g t ht

omit [CompleteSpace V] in
theorem physicalCompact_fiberLocal d a b M v :
    FiberLocal (V := V) (physicalCompact d a b M ((0 : S), v)) := by
  intro f g s he r Y
  simp [physicalCompact, pullback, comp_apply, TransportPrimitive.compactIntegral,
    TransportPrimitive.pastIntegral, normalizeSource,
    liftChart, he]

omit [CompleteSpace V] in
theorem physicalAlias_fiberLocal d a b M v :
    FiberLocal (V := V) (physicalAlias d a b M ((0 : S), v)) := by
  intro f g s he r Y
  simp [physicalAlias, normalizeSource,
    liftChart, he]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem weightedSource_fiberLocal :
    FiberLocal (S := S) PressureStream.weightedSource := by
  intro f g s he r Y
  simp [PressureStream.weightedSource, he]

theorem streamPotential_fiberLocal d a b M v :
    FiberLocal (PressureStream.streamPotential d a b M ((0 : S), v)) := by
  intro f g s he r Y
  exact congrArg (fun x => x / r)
    (physicalCompact_fiberLocal d a b M v _ _ s
      (weightedSource_fiberLocal f g s he) r Y)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem liftedTorusAverage_fiberLocal :
    FiberLocal (S := S) MeanMomentBounds.liftedTorusAverage := by
  intro f g s he r Y
  exact PressureStream.torusAverage_congr_slice (r, s) (he r)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem liftedPressureMass_fiberLocal :
    FiberLocal (S := S) MeanMomentBounds.liftedPressureMass := by
  intro f g s he r Y
  apply integral_congr_ae
  exact Eventually.of_forall fun x => PressureStream.torusAverage_congr_slice (x, s) (he x)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem pressureSource_fiberLocal a b hab :
    FiberLocal (S := S) (PressureStream.pressureSource a b hab) := by
  intro f g s he r Y
  simp only [PressureStream.pressureSource, he]
  rw [show PressureStream.pressureMass f s = PressureStream.pressureMass g s from
    liftedPressureMass_fiberLocal f g s he r Y]

theorem meanPressure_fiberLocal d a b M hab v :
    FiberLocal (S := S) (PressureStream.meanPressure d a b M hab v) := by
  intro f g s he r Y
  exact physicalCompact_fiberLocal d a b M v _ _ s (pressureSource_fiberLocal a b hab f g s he) r Y

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem centered_fiberLocal : FiberLocal (S := S) TemporalMeanUpdate.centered := by
  intro f g s he r Y
  exact congrArg₂ (fun x y => x - y) (he r Y)
    (liftedTorusAverage_fiberLocal f g s he r Y)

section LocalSmoothness

variable [FiniteDimensional ℝ S]

omit [CompleteSpace V] in
/-- A proved fiber-local operator transfers its global smoothness theorem to
local input data.  No global extension is an input to this theorem. -/
theorem FiberLocal.contDiffOn_of_supported
    {T : (PressureStream.Lift S → V) → PressureStream.Lift S → W}
    (hT : FiberLocal T) {a b}
    (hTs : ∀ f, ContDiff ℝ ∞ f → RadialAlias.RadiallySupported a b f → ContDiff ℝ ∞ (T f))
    {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hs : SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (T f) (slowDomain U) := by
  intro p hp
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  exact ((hTs _ hcf (localize_supported hcs hs)).contDiffAt.congr_of_eventuallyEq
    ((hT.germ he).eventuallyEq p.1 p.2.2).symm).contDiffWithinAt

theorem physicalCompact_contDiffOn {d a b M}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    {U} (hU : IsOpen U) {f : PressureStream.Lift S → V}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hs : SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (physicalCompact d a b M ((0 : S), v) f) (slowDomain U) :=
  (physicalCompact_fiberLocal d a b M v).contDiffOn_of_supported
    (fun _ h hc => physicalCompact_contDiff ha hab hd h hc M (0, v)) hU hf hs

theorem streamPotential_contDiffOn {d a b M}
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
    {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hs : SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (PressureStream.streamPotential d a b M ((0 : S), v) f) (slowDomain U) :=
  (streamPotential_fiberLocal d a b M v).contDiffOn_of_supported
    (fun _ h hc => PressureStream.streamPotential_contDiff ha hab hd (0, v) h hc) hU hf hs

theorem liftedPressureMass_contDiffOn {a b}
    {U} (hU : IsOpen U) {f : PressureStream.Lift S → ℝ}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hs : SupportedOn a b U f) :
    ContDiffOn ℝ ∞ (MeanMomentBounds.liftedPressureMass f) (slowDomain U) :=
  liftedPressureMass_fiberLocal.contDiffOn_of_supported
    (fun _ h hc => MeanMomentBounds.liftedPressureMass_contDiff h hc) hU hf hs

theorem meanClass_physicalCompact {a b d cL cR}
    ha (hab : a < b) (hd : 0 < d) hcL hcR
    ε L hε hεone hL
    U hU α (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane)
    (f : ℕ → PressureStream.Lift S → V)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hs : ∀ n, SupportedOn a b U (f n))
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n => physicalCompact d a b (M n) ((0 : S), v n) (f n)) := by
  refine ⟨hclass.weight_nonneg, ?_, ?_⟩
  · intro n
    exact (physicalCompact_contDiffOn ha hab hd (v n) hU (hf n) (hs n)).mono (fun _ hp => hp.2)
  · intro m
    obtain ⟨C, hC, k, hb⟩ := hclass.bounds m
    obtain ⟨K, hK, hA⟩ := physicalCompact_finiteJets_fiber (S := S) (V := V) ha hab hd hcL hcR k m
    refine ⟨K * C, mul_nonneg hK hC, k, ?_⟩
    intro n p hp j hj
    obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp.2 (hf n)
    have hB := hA (M n) (v n) _ hcf (localize_supported hcs (hs n))
      (C * ε n ^ α * L n ^ k) (mul_nonneg (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le)
          (pow_nonneg (zero_le_one.trans (hL n)) _) : 0 ≤ C * ε n ^ α * L n ^ k) p.2.1 (show ∀ i ≤ m, ∀ R ∈ Ioo a b, ∀ Y,
        ‖iteratedFDeriv ℝ i (localize c (f n)) (R, (p.2.1, Y))‖ ≤
          (C * ε n ^ α * L n ^ k) * logWeight cL cR a b k R by
          intro i hi R hR Y
          rw [he.jet_eq i R Y]
          have h := hb n (R, (p.2.1, Y)) ⟨hR, hp.2⟩ i hi
          rwa [localStrip_majorant_eq ha hcL hcR ε L hε hεone hL U hU α C k n _ hR] at h) p hp.1 rfl j hj
    rw [(physicalCompact_fiberLocal d a b (M n) (v n)).germ he |>.jet_eq j p.1 p.2.2] at hB
    rw [localStrip_majorant_eq ha hcL hcR ε L hε hεone hL U hU α (K * C) k n p hp.1]
    exact hB.trans_eq (by ring)

end LocalSmoothness

section AffineIntegral

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem affineAverage_jet_bound L (hL : ‖L‖ ≤ 1)
    v {a b} (hab : a ≤ b) {f : E → F} (hf : ContDiff ℝ ∞ f)
    j (x : D) C
    (hC : ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ j f (L x + t • v)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (MeanMomentBounds.affineAverage L v a b f) x‖ ≤ C * (b - a) := by
  rw [(fun L (hL : ‖L‖ ≤ 1)
      v {a b : ℝ} (hab : a ≤ b) {f : E → F} (hf : ContDiff ℝ ∞ f)
      j x ↦ show iteratedFDeriv ℝ j (MeanMomentBounds.affineAverage L v a b f) x =
        ∫ t in a..b, iteratedFDeriv ℝ j (fun y => f (L y + t • v)) x by
      let μ := volume.restrict (Ioc a b)
      let g : D → ℝ → F := fun y t => f (L y + t • v)
      rw [(show MeanMomentBounds.affineAverage L v a b f = fun y => ∫ t, g y t ∂μ by
          funext y
          exact intervalIntegral.integral_of_le hab)]
      simpa [μ, ← intervalIntegral.integral_of_le hab] using (SmoothParameterIntegral.iteratedFDeriv_integral (Eventually.of_forall fun t => hf.comp (L.contDiff.add contDiff_const) : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (g · t)) (show ∀ k y, AEStronglyMeasurable (SmoothParameterIntegral.jet g k y) μ by
          intro k y
          rw [(funext fun t => MeanMomentBounds.iteratedFDeriv_affine L (t • v) hf k y : SmoothParameterIntegral.jet g k y = fun t =>
              (iteratedFDeriv ℝ k f (L y + t • v)).compContinuousLinearMap (fun _ => L))]
          exact ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous.comp
              ((hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
                (continuous_const.add (continuous_id.smul continuous_const))) : Continuous (fun t =>
              (iteratedFDeriv ℝ k f (L y + t • v)).compContinuousLinearMap (fun _ => L))).aestronglyMeasurable) (show SmoothParameterIntegral.LocallyDominated g μ by
          intro k y
          obtain ⟨δ, hδ, C, hC⟩ := TransportPrimitive.uniform_local_bound ((hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
              ((L.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)) : Continuous (fun q => iteratedFDeriv ℝ k f (L q.1 + q.2 • v))) y a b
          refine ⟨δ, hδ, fun _ => C, integrable_const _, ?_⟩
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          intro z hz
          exact (MeanMomentBounds.norm_iteratedFDeriv_affine_le L hL (t • v) hf k z).trans
            (hC z hz t (by simpa [uIcc_of_le hab] using Ioc_subset_Icc_self ht))) j x)) L hL v hab hf]
  simpa [abs_of_nonneg (sub_nonneg.2 hab)] using (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun t ht => (MeanMomentBounds.norm_iteratedFDeriv_affine_le L hL (t • v) hf j x).trans
        (hC t (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc ht))))

end AffineIntegral

theorem liftedTorusAverage_jet_bound {f : PressureStream.Lift S → ℝ}
    (hf : ContDiff ℝ ∞ f) j p C
    (hb : ∀ Y, ‖iteratedFDeriv ℝ j f (p.1, (p.2.1, Y))‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (MeanMomentBounds.liftedTorusAverage f) p‖ ≤ C := by
  rw [MeanMomentBounds.liftedTorusAverage_eq_affine]
  have hi := affineAverage_jet_bound (MeanMomentBounds.eraseAuxY (P := S))
    (MeanMomentBounds.norm_eraseAuxY_le (P := S))
    (MeanMomentBounds.auxY (P := S)) zero_le_one
    (MeanMomentBounds.affineAverage_contDiff (MeanMomentBounds.eraseAuxX (P := S))
      (MeanMomentBounds.auxX (P := S)) 0 1 hf)
    j p C
  simp only [sub_zero, mul_one] at hi
  apply hi
  intro t ht
  rw [MeanMomentBounds.eraseAuxY_add_smul]
  simpa only [sub_zero, mul_one] using (affineAverage_jet_bound (MeanMomentBounds.eraseAuxX (P := S))
      (MeanMomentBounds.norm_eraseAuxX_le (P := S))
      (MeanMomentBounds.auxX (P := S)) zero_le_one hf j (p.1, (p.2.1, (p.2.2.1, t))) C
      (fun u _ => by simpa only [MeanMomentBounds.eraseAuxX_add_smul] using hb (u, t)))

section LocalClasses

variable [FiniteDimensional ℝ S]

omit [CompleteSpace V] in
theorem FiberLocal.contDiffOn
    {T : (PressureStream.Lift S → V) → PressureStream.Lift S → W}
    (hT : FiberLocal T) (hTs : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f))
    {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) :
    ContDiffOn ℝ ∞ (T f) (slowDomain U) := by
  intro p hp
  obtain ⟨c, _, _, hcf, he⟩ := exists_fiber_localization hU hp hf
  exact ((hTs _ hcf).contDiffAt.congr_of_eventuallyEq
    ((hT.germ he).eventuallyEq p.1 p.2.2).symm).contDiffWithinAt

theorem FiberLocal.contDiffOn_of_periodic
    {T : (PressureStream.Lift S → ℝ) → PressureStream.Lift S → ℝ}
    (hT : FiberLocal T)
    (hTs : ∀ f, ContDiff ℝ ∞ f → PressureStream.TorusPeriodicLift f → ContDiff ℝ ∞ (T f))
    {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hp : PeriodicOn U f) :
    ContDiffOn ℝ ∞ (T f) (slowDomain U) := by
  intro p hpu
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hpu hf
  exact ((hTs _ hcf (localize_periodic hcs hp)).contDiffAt.congr_of_eventuallyEq
    ((hT.germ he).eventuallyEq p.1 p.2.2).symm).contDiffWithinAt

omit [CompleteSpace V] [NormedSpace ℝ W] in
theorem FiberLocal.supportedOn
    {T : (PressureStream.Lift S → V) → PressureStream.Lift S → W}
    (hT : FiberLocal T) {a b}
    (hTs : ∀ f, ContDiff ℝ ∞ f → RadialAlias.RadiallySupported a b f →
      RadialAlias.RadiallySupported a b (T f))
    {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f (slowDomain U)) (hs : SupportedOn a b U f) :
    SupportedOn a b U (T f) := by
  intro p hp hn
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  exact hTs _ hcf (localize_supported hcs hs) (show T (localize c f) p ≠ 0 by simpa [(((hT.germ he).eventuallyEq p.1 p.2.2).self_of_nhds)] using hn)

theorem liftedTorusAverage_contDiffOn {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U)) :
    ContDiffOn ℝ ∞ (MeanMomentBounds.liftedTorusAverage f) (slowDomain U) :=
  liftedTorusAverage_fiberLocal.contDiffOn
    (fun _ h => MeanMomentBounds.liftedTorusAverage_contDiff h) hU hf

theorem liftedTorusAverage_supportedOn {a b} {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hs : SupportedOn a b U f) :
    SupportedOn a b U (MeanMomentBounds.liftedTorusAverage f) :=
  liftedTorusAverage_fiberLocal.supportedOn
    (fun _ _ h => MeanMomentBounds.liftedTorusAverage_supported h) hU hf hs

theorem centered_contDiffOn {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U)) :
    ContDiffOn ℝ ∞ (TemporalMeanUpdate.centered f) (slowDomain U) :=
  centered_fiberLocal.contDiffOn (fun _ h => TemporalMeanUpdate.centered_smooth h) hU hf

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
theorem centered_periodicOn {U} {f : PressureStream.Lift S → ℝ}
    (hp : PeriodicOn U f) : PeriodicOn U (TemporalMeanUpdate.centered f) := by
  intro r s hs Y k
  exact congrArg (· - PressureStream.torusAverage f (r, s)) (hp r s hs Y k)

theorem meanClass_liftedTorusAverage {a b cL cR}
    ha hcL hcR
    ε L hε hεone hL
    U hU {α} {f : ℕ → PressureStream.Lift S → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n => MeanMomentBounds.liftedTorusAverage (f n)) := by
  refine ⟨hclass.weight_nonneg,
    fun n => (liftedTorusAverage_contDiffOn hU (hf n)).mono (fun _ hp => hp.2), ?_⟩
  intro m
  obtain ⟨C, hC, k, hb⟩ := hclass.bounds m
  refine ⟨C, hC, k, ?_⟩
  intro n p hp j hj
  obtain ⟨c, _, _, hcf, he⟩ := exists_fiber_localization hU hp.2 (hf n)
  have hA := liftedTorusAverage_jet_bound hcf j p
    (majorant (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU)
      (fun _ x => (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU).zeta x)
      α C k n p) (fun Y => by
        rw [he.jet_eq j p.1 Y]
        exact hb n (p.1, (p.2.1, Y)) hp j hj)
  rwa [(liftedTorusAverage_fiberLocal.germ he).jet_eq j p.1 p.2.2] at hA

omit [CompleteSpace V] in
theorem jet_zero_outside {a b} {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → V} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hs : SupportedOn a b U f) {p} (hp : p.2.1 ∈ U)
    (hr : p.1 ∉ Ioo a b) j : iteratedFDeriv ℝ j f p = 0 := by
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  rw [← he.jet_eq j p.1 p.2.2]
  exact MeanMomentBounds.supported_zero_outside_open
    (TransportPrimitive.iteratedFDeriv_contDiff hcf j).continuous
    (TransportPrimitive.iteratedFDeriv_supported (localize_supported hcs hs) j) hr

/-- Uniform band jets on the valid slow domain, including all radial edges. -/
noncomputable def LocalBandJets (U : Set S) (ε L : ℕ → ℝ) (α : ℝ)
    (f : ℕ → PressureStream.Lift S → V) : Prop :=
  ∀ m, ∃ C, 0 ≤ C ∧ ∃ k, ∀ n p, p.2.1 ∈ U → ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (f n) p‖ ≤ C * ε n ^ α * L n ^ k

omit [CompleteSpace V] in
theorem meanClass_localBandJets {a b cL cR}
    ha hcL hcR
    ε L hε hεone hL
    U hU {α} {f : ℕ → PressureStream.Lift S → V}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hs : ∀ n, SupportedOn a b U (f n))
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f) :
    LocalBandJets U ε L α f := by
  intro m
  obtain ⟨C, hC, k, hb⟩ := hclass.bounds m
  obtain ⟨B, hB, hA⟩ := weight_uniform_bound hcL hcR (logLength a b) k
  refine ⟨C * B, mul_nonneg hC hB, k, ?_⟩
  intro n p hp j hj
  by_cases hr : p.1 ∈ Ioo a b
  · have he := hb n p ⟨hr, hp⟩ j hj
    rw [localStrip_majorant_eq ha hcL hcR ε L hε hεone hL U hU α C k n p hr] at he
    calc
      _ ≤ (C * ε n ^ α * L n ^ k) * logWeight cL cR a b k p.1 := he
      _ ≤ (C * ε n ^ α * L n ^ k) * B :=
        mul_le_mul_of_nonneg_left (hA _ (logPosition_mem ha hr)) (mul_nonneg (mul_nonneg hC (rpow_pos_of_pos (hε n) α).le)
            (pow_nonneg (zero_le_one.trans (hL n)) _) : 0 ≤ C * ε n ^ α * L n ^ k)
      _ = _ := by ring
  · grind [jet_zero_outside hU (hf n) (hs n) hp hr j, norm_zero, jet_zero_outside, mul_nonneg, rpow_pos_of_pos, pow_nonneg, zero_le_one]

end LocalClasses

omit [CompleteSpace V] in
theorem memClass_restrict {a b cL cR}
    ha hcL hcR
    ε L hε hεone hL
    U hU {α} {w : ℕ → PressureStream.Lift S → ℝ}
    {f : ℕ → PressureStream.Lift S → V}
    (hf : MemClass (logStripData a b cL cR ha hcL hcR ε L hε hεone hL) w α f) :
    MemClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) w α f := by
  refine ⟨fun n p hp => hf.weight_nonneg n p hp.1,
    fun n => (hf.smooth n).mono (fun _ hp => hp.1), ?_⟩
  intro m
  obtain ⟨C, hC, k, hb⟩ := hf.bounds m
  exact ⟨C, hC, k, fun n p hp j hj => hb n p hp.1 j hj⟩

section PressureClasses

variable [FiniteDimensional ℝ S]

theorem LocalBandJets.liftedPressureMass {a b} (hab : a ≤ b)
    {U} (hU : IsOpen U) {ε L} {α}
    {f : ℕ → PressureStream.Lift S → ℝ} (hjets : LocalBandJets U ε L α f)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hs : ∀ n, SupportedOn a b U (f n)) :
    LocalBandJets U ε L α (fun n => MeanMomentBounds.liftedPressureMass (f n)) := by
  intro m
  obtain ⟨C, hC, k, hb⟩ := hjets m
  refine ⟨C * (b - a), mul_nonneg hC (sub_nonneg.2 hab), k, ?_⟩
  intro n p hp j hj
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp (hf n)
  have hA := (fun {a b : ℝ} hab
      {f : PressureStream.Lift S → ℝ} (hf : ContDiff ℝ ∞ f)
      (hs : RadialAlias.RadiallySupported a b f) j
      p C
      (hb : ∀ R ∈ Icc a b, ∀ Y, ‖iteratedFDeriv ℝ j f (R, (p.2.1, Y))‖ ≤ C) ↦ show ‖iteratedFDeriv ℝ j (MeanMomentBounds.liftedPressureMass f) p‖ ≤ C * (b - a) by
      have hF := MeanMomentBounds.liftedTorusAverage_contDiff hf
      have hsF := MeanMomentBounds.liftedTorusAverage_supported hs
      rw [MeanMomentBounds.liftedPressureMass_eq, TransportPrimitive.iteratedFDeriv_totalIntegral hF hsF]
      have he := TransportPrimitive.totalIntegral_norm_le
        (M := 0) (v := ((0 : S), (0 : PressureStream.Plane))) hab
        (freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hF j).continuous p.2.1)
        (freezeSlow_supported (TransportPrimitive.iteratedFDeriv_supported hsF j) p.2.1)
        (fun R hR Y => liftedTorusAverage_jet_bound hf j (R, (p.2.1, Y.2)) C (hb R hR)) p
      simp only [totalIntegral_freeze] at he
      exact he) hab hcf (localize_supported hcs (hs n)) j p
    (C * ε n ^ α * L n ^ k) (fun R _ Y => by
      rw [he.jet_eq j R Y]
      exact hb n (R, (p.2.1, Y)) hp j hj)
  rw [(liftedPressureMass_fiberLocal.germ he).jet_eq j p.1 p.2.2] at hA
  exact hA.trans_eq (by ring)

omit [FiniteDimensional ℝ S] in
theorem meanClass_radialMultiply {a b cL cR}
    ha hcL hcR
    ε L hε hεone hL
    U hU {α} {f : ℕ → PressureStream.Lift S → ℝ}
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f)
    {φ} (hφ : ContDiff ℝ ∞ φ) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n p => φ p.1 * f n p) := by
  have h := MeanIncrementBounds.Class.coefficient_mul (memClass_restrict ha hcL hcR ε L hε hεone hL U hU
      (MeanMomentBounds.radialCoefficient_unweighted (P := S × PressureStream.Plane) (b := b)
        ha hcL hcR ε L hε hεone hL hφ)) hclass
  simp [zero_add] at h
  exact h

end PressureClasses

section MomentsAndChanges

variable [FiniteDimensional ℝ S]

noncomputable def localSlowStripData (U : Set S) (hU : IsOpen U)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n) :
    StripData S :=
  { MeanMomentBounds.slowStripData ε L hε hεone hL with
    domain := U, isOpen_domain := hU
    delta_pos := fun _ _ => zero_lt_one
    zeta_smooth := contDiffOn_const
    zeta_nonneg := fun _ _ => zero_le_one }

end MomentsAndChanges

/-! ## Exact identification of the positive-time normalized rank domain -/

noncomputable def normalizedSlowDomain (coord qlo qhi : ℝ) : Set PressureStream.Plane :=
  {s | 0 < s.1 ∧ SimilarityCoordinates.coordinateQ coord (s.1, s.2) ∈ Ioo qlo qhi}

theorem normalizedSlowDomain_open {coord} (hc : 0 < coord) (hc1 : coord < 1)
    qlo qhi : IsOpen (normalizedSlowDomain coord qlo qhi) := by
  convert! ((MeanRankUpdate.normalizedDomain_isOpen hc hc1 qlo qhi (-1) 1).preimage
      (show Continuous (fun s => ((0 : ℝ), (s, (0 : PressureStream.Plane)))) from
        continuous_const.prodMk (continuous_id.prodMk continuous_const))) using 1
  ext s
  have chartQ_eq_slow (coord : ℝ) (p : MeanRankUpdate.ChartPoint) :
      MeanRankUpdate.chartQ coord p = SimilarityCoordinates.coordinateQ coord (p.2.1.1, p.2.1.2) := rfl
  simp [normalizedSlowDomain, MeanRankUpdate.normalizedDomain, chartQ_eq_slow,
    PhysicalCoordinateBounds.positiveTime]

section TemporalClasses

variable [FiniteDimensional ℝ S]

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
theorem temporalInverse_fiberLocal : FiberLocal (S := S) TemporalMeanUpdate.temporalInverse := by
  intro f g s he r Y
  dsimp [TemporalMeanUpdate.temporalInverse, SmoothFamilyTorusInverse.inverse]
  rw [(show SmoothFamilyTorusInverse.coefficient (TemporalMeanUpdate.sourceToFamily f) (r, s) =
      SmoothFamilyTorusInverse.coefficient (TemporalMeanUpdate.sourceToFamily g) (r, s) by
      funext k
      unfold SmoothFamilyTorusInverse.coefficient
      rw [(show SmoothFamilyTorusInverse.slice (TemporalMeanUpdate.sourceToFamily f) (r, s) =
      SmoothFamilyTorusInverse.slice (TemporalMeanUpdate.sourceToFamily g) (r, s) by
          funext Z
          exact congrArg Complex.ofReal (he r Z))])]

theorem temporalInverse_contDiffOn {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hp : PeriodicOn U f) :
    ContDiffOn ℝ ∞ (TemporalMeanUpdate.temporalInverse f) (slowDomain U) := by simp_all [temporalInverse_fiberLocal.contDiffOn_of_periodic, TemporalMeanUpdate.temporalInverse_smooth]

omit [FiniteDimensional ℝ S] in
omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
theorem desiredIncrement_fiberLocal h n :
    FiberLocal (S := S) (TemporalMeanUpdate.desiredIncrement h n) := by
  intro f g s he r Y
  exact congrArg (fun x => -TemporalMeanUpdate.chartPrefactor h n * x)
    (temporalInverse_fiberLocal _ _ s (centered_fiberLocal f g s he) r Y)

theorem desiredIncrement_contDiffOn h n {U} (hU : IsOpen U)
    {f : PressureStream.Lift S → ℝ} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hp : PeriodicOn U f) :
    ContDiffOn ℝ ∞ (TemporalMeanUpdate.desiredIncrement h n f) (slowDomain U) :=
  (desiredIncrement_fiberLocal h n).contDiffOn_of_periodic
    (fun _ hf hp => TemporalMeanUpdate.desiredIncrement_smooth h n hf hp) hU hf hp

end TemporalClasses

theorem totalIntegral_jet_bound_fiber {a b M} (hab : a ≤ b) v
    {f : PressureStream.Lift S → V} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) j
    (p : PressureStream.Lift S) C
    (hb : ∀ R ∈ Icc a b, ∀ Y, ‖iteratedFDeriv ℝ j f (R, (p.2.1, Y))‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), v) f) p‖ ≤ C * (b - a) := by
  rw [TransportPrimitive.iteratedFDeriv_totalIntegral hf hs]
  have he := TransportPrimitive.totalIntegral_norm_le (M := M) (v := ((0 : S), v)) hab
    (freezeSlow_continuous (TransportPrimitive.iteratedFDeriv_contDiff hf j).continuous p.2.1)
    (freezeSlow_supported (TransportPrimitive.iteratedFDeriv_supported hs j) p.2.1)
    (fun R hR Y => hb R hR Y.2) p
  simp only [totalIntegral_freeze] at he
  exact he

section AliasClasses

variable [FiniteDimensional ℝ S]

end AliasClasses

section FinalStreamClasses

variable [FiniteDimensional ℝ S]

theorem meanClass_streamPotential {a b d cL cR}
    ha (hab : a < b) (hd : 0 < d) hcL hcR
    ε L hε hεone hL
    U hU {α} {f}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (slowDomain U))
    (hs : ∀ n, SupportedOn a b U (f n))
    (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f)
    (M : ℕ → ℝ) (v : ℕ → PressureStream.Plane) :
    MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
      (fun n => PressureStream.streamPotential d a b (M n) ((0 : S), v n) (f n)) := by
  exact (fun {a b cL cR : ℝ}
      ha hcL hcR
      (ε L : ℕ → ℝ) hε hεone hL
      U hU {α : ℝ} {f : ℕ → PressureStream.Lift S → ℝ}
      (hclass : MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α f) ↦ show MeanClass (localStripData a b cL cR ha hcL hcR ε L hε hεone hL U hU) α
        (fun n => PressureStream.divideRadius (f n)) by
      let φ : ℝ → ℝ := fun r => (positiveRadius (a / 4) r)⁻¹
      apply MeanRankUpdate.meanClass_congr_on
        (meanClass_radialMultiply ha hcL hcR ε L hε hεone hL U hU hclass ((positiveRadius_contDiff (a / 4)).inv
            (fun r => (positiveRadius_pos (by positivity) r).ne') : ContDiff ℝ ∞ φ))
      intro n p hp
      dsimp [PressureStream.divideRadius, φ]
      rw [positiveRadius_eq_self (show 0 < a / 4 by positivity) (by linarith [hp.1.1])]
      simp [div_eq_mul_inv, mul_comm]) ha hcL hcR ε L hε hεone hL U hU (meanClass_physicalCompact ha hab hd hcL hcR ε L hε hεone hL U hU α M v
          (fun n => PressureStream.weightedSource (f n))
          (fun n => contDiffOn_fst.mul (hf n))
          (fun n p hp hn => hs n p hp (right_ne_zero_of_mul hn)) (meanClass_radialMultiply ha hcL hcR ε L hε hεone hL U hU hclass (φ := id) contDiff_id))

end FinalStreamClasses

section ActualTemporalUpdate

variable [FiniteDimensional ℝ S]

theorem desiredIncrement_zeroMean_on h n {U} (hU : IsOpen U)
    {f} (hf : ContDiffOn ℝ ∞ f (slowDomain U))
    (hper : PeriodicOn U f) (p : ℝ × S) (hp : p.2 ∈ U) :
    PressureStream.torusAverage (TemporalMeanUpdate.desiredIncrement h n f) p = 0 := by
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  rw [← PressureStream.torusAverage_congr_slice p ((((desiredIncrement_fiberLocal h n).germ he).self_of_nhds) p.1)]
  exact TemporalMeanUpdate.desiredIncrement_zeroMean h n hcf (localize_periodic hcs hper) p

end ActualTemporalUpdate

end NavierStokes.PhysicalMeanDomain
