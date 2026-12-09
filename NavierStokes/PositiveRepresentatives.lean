module

public import NavierStokes.PrimaryRepresentatives
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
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
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real

@[expose] public section

/-!
# Positive-time representatives and the genuine stable inverse branch

The totalized `coordinateQ` is used only at positive time.  A different,
constructed inverse extends the stable branch across its regular zero-time
face.  The actual mask representatives stay at positive time.
-/

noncomputable section

namespace NavierStokes.PositiveRepresentatives

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace
open SimilarityCoordinates

abbrev Slow := PhaseCalculus.Slow
abbrev Label := PartitionedCovariance.UnsignedLabel

noncomputable def positiveTime : Set Slow := {p | 0 < p.2.2}
noncomputable def positivePart (K : Set Slow) : Set Slow := K ∩ positiveTime
noncomputable def ActiveLabel (K : Set Slow) := PrimaryRepresentatives.ActiveLabel (positivePart K)
noncomputable def representative (K : Set Slow) (L : ActiveLabel K) : Slow :=
  PrimaryRepresentatives.representative (positivePart K) L

theorem positiveTime_open : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_snd.snd

theorem positiveTime_convex : Convex ℝ positiveTime := by
  intro x hx y hy a b ha hb hab
  change 0 < a * x.2.2 + b * y.2.2
  rcases eq_or_lt_of_le ha with rfl | ha'
  · aesop
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

theorem representative_mem K L : representative K L ∈ K :=
  (PrimaryRepresentatives.representative_mem (positivePart K) L).1

theorem representative_time_pos K L :
    0 < (representative K L).2.2 :=
  (PrimaryRepresentatives.representative_mem (positivePart K) L).2

theorem representative_mem_tsupport K L :
    representative K L ∈ tsupport (PrimaryRepresentatives.nativeMask L.val.1 L.val.2) :=
  PrimaryRepresentatives.representative_mem_tsupport (positivePart K) L

theorem representative_enlarged_distance K L
    {p : Slow} (hp : p ∈ PrimaryRepresentatives.gridBox L.val.1 L.val.2 2) :
    ‖p - representative K L‖ ≤ 3 / ChartScales.S L.val.1 ^ 3 :=
  PrimaryRepresentatives.representative_enlarged_distance (positivePart K) L hp

theorem physicalMask_has_positive_representative {h a b} (L : Label) (hL : 1 ≤ L.1)
    {q} {x} (hq : 0 < q) (hR : 0 ≤ x 0) (hT : 0 < x 2)
    (he : forwardScalar (2 * h) (x 1) q = x 2)
    (hX : x 0 ^ 2 / (2 * q) ∈ Icc a b)
    (hm : PartitionedCovariance.mask (CoordinateAlgebra.D h) L q x ≠ 0) :
    ∃ A : ActiveLabel (PrimaryRepresentatives.referenceCompact h a b), A.val = L := by
  apply PrimaryRepresentatives.physicalMask_active
  · exact hL
  · refine ⟨PrimaryRepresentatives.physicalMask_normalized_mem L hq hR hT.le he hX hm, ?_⟩
    rw [PrimaryRepresentatives.normalizedSlow_coordinates]
    exact div_pos hT (ChartScales.Q_pos _)
  · exact hm

/-! ## A smooth inverse on the stable branch, including its zero-time face -/

noncomputable def stableSource (a : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < scalarSlope a p.2 p.1}

noncomputable def stableTarget (a : ℝ) : Set (ℝ × ℝ) := forwardMap a '' stableSource a

theorem stableSource_open a : IsOpen (stableSource a) := by
  apply isOpen_iff_mem_nhds.2
  intro p hp
  exact (continuousAt_fst.eventually (Ioi_mem_nhds hp.1) : ∀ᶠ x in 𝓝 p, 0 < x.1).and (((fun {a : ℝ} {p : ℝ × ℝ} hp ↦ (contDiffAt_const.sub (((contDiffAt_snd.pow 2).mul contDiffAt_const).mul
      (contDiffAt_fst.rpow_const_of_ne hp)) : ContDiffAt ℝ ∞ (fun x => scalarSlope a x.2 x.1) p)) hp.1.ne').continuousAt.eventually (Ioi_mem_nhds hp.2) : ∀ᶠ x in 𝓝 p, 0 < scalarSlope a x.2 x.1)

theorem scalarSlope_lower_of_nonnegative {a q z} (ha : 0 ≤ a) (hq : 0 < q)
    (hf : 0 ≤ forwardScalar a z q) : 1 - a ≤ scalarSlope a z q := by
  have hs : z ^ 2 * q ^ a / q ≤ 1 := (div_le_one hq).2 (by
    dsimp [forwardScalar] at hf
    linarith)
  have hm := mul_le_mul_of_nonneg_left hs ha
  rw [scalarSlope, rpow_sub_one hq.ne']
  calc
    1 - a ≤ 1 - a * (z ^ 2 * q ^ a / q) := by linarith
    _ = _ := by ring

theorem scalarSlope_mono {a z q r} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hqr : q ≤ r) : scalarSlope a z q ≤ scalarSlope a z r := by
  have hp := rpow_le_rpow_of_nonpos hq hqr (sub_nonpos.2 ha1)
  have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg (sq_nonneg z) ha)
  dsimp [scalarSlope]
  linarith

theorem forwardScalar_lt_on_stable {a z q r} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hm : 0 < scalarSlope a z q) (hqr : q < r) :
    forwardScalar a z q < forwardScalar a z r := by
  have hd (s : ℝ) (hs : s ∈ Icc q r) := (fun {a z q : ℝ} (hq : q ≠ 0) ↦ show HasDerivAt (forwardScalar a z) (scalarSlope a z q) q by
      have hd := (hasDerivAt_id q).sub
        (((hasDerivAt_id q).rpow_const (p := a) (Or.inl hq)).const_mul (z ^ 2))
      convert! hd using 1
      simp [scalarSlope, mul_assoc]) (a := a) (z := z)
    (hq.trans_le hs.1).ne'
  exact (strictMonoOn_of_deriv_pos (convex_Icc q r)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => by
        rw [(hd s (interior_subset hs)).deriv]
        exact hm.trans_le (scalarSlope_mono ha ha1 hq (interior_subset hs).1)) : StrictMonoOn (forwardScalar a z) (Icc q r)) ⟨le_rfl, hqr.le⟩ ⟨hqr.le, le_rfl⟩ hqr

theorem forwardMap_injOn_stable {a} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    InjOn (forwardMap a) (stableSource a) := by
  rintro ⟨q, z⟩ hq ⟨r, w⟩ hr he
  have hz : z = w := congrArg Prod.snd he
  subst w
  have hf : forwardScalar a z q = forwardScalar a z r := congrArg Prod.fst he
  exact Prod.ext (show q = r by
      rcases lt_trichotomy q r with hlt | heq | hgt
      · exact False.elim ((ne_of_lt (forwardScalar_lt_on_stable ha ha1 hq.1 hq.2 hlt)) hf)
      · exact heq
      · exact False.elim ((ne_of_lt (forwardScalar_lt_on_stable ha ha1 hr.1 hr.2 hgt)) hf.symm)) rfl

noncomputable def stableInverse (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if hp : p ∈ stableTarget a then Classical.choose hp else (1, p.2)

theorem stableInverse_spec {a} {p} (hp : p ∈ stableTarget a) :
    stableInverse a p ∈ stableSource a ∧ forwardMap a (stableInverse a p) = p := by
  simp [stableInverse, dite_eq_left hp]
  exact Classical.choose_spec hp

theorem stableInverse_forwardMap {a} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {p} (hp : p ∈ stableSource a) : stableInverse a (forwardMap a p) = p := by
  have hs := stableInverse_spec (show forwardMap a p ∈ stableTarget a from ⟨p, hp, rfl⟩)
  exact forwardMap_injOn_stable ha ha1 hs.1 hp hs.2

theorem stableTarget_open a : IsOpen (stableTarget a) := by
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨p, hp, rfl⟩
  have hsm := forwardMap_smooth (a := a) hp.1.ne'
  have hA := forwardMap_hasFDerivAt (a := a) hp.1.ne' hp.2.ne'
  have hs := hsm.hasStrictFDerivAt' hA (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  change forwardMap a ⁻¹' stableTarget a ∈ 𝓝 p
  filter_upwards [(stableSource_open a).mem_nhds hp] with x hx
  exact ⟨x, hx, rfl⟩

theorem stableInverse_smoothAt {a} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {p} (hp : p ∈ stableTarget a) : ContDiffAt ℝ ∞ (stableInverse a) p := by
  rcases hp with ⟨q, hq, rfl⟩
  have hsm := forwardMap_smooth (a := a) hq.1.ne'
  have hA := forwardMap_hasFDerivAt (a := a) hq.1.ne' hq.2.ne'
  have hs := hsm.hasStrictFDerivAt' hA (by simp)
  exact (hsm.to_localInverse hA (by simp)).congr_of_eventuallyEq (hs.localInverse_unique (show ∀ᶠ x in 𝓝 q, stableInverse a (forwardMap a x) = x by
      filter_upwards [(stableSource_open a).mem_nhds hq] with x hx
      exact stableInverse_forwardMap ha ha1 hx))

theorem positiveTime_mem_stableTarget {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : 0 < p.1) : p ∈ stableTarget a := by
  have hq := coordinateQ_spec ha ha1 hp
  refine ⟨(coordinateQ a p, p.2), ⟨hq.1, ?_⟩, Prod.ext hq.2 rfl⟩
  exact scalarSlope_pos ha ha1 hq.1 (by rwa [hq.2])

theorem stableInverse_eq_inverseMap {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : 0 < p.1) : stableInverse a p = inverseMap a p := by
  have hs := stableInverse_spec (positiveTime_mem_stableTarget ha ha1 hp)
  have hz : (stableInverse a p).2 = p.2 := by
    simpa [forwardMap] using congrArg (fun x => x.2) hs.2
  apply Prod.ext
  · change _ = coordinateQ a p
    apply eq_coordinateQ ha ha1 hp hs.1.1
    have hq := congrArg Prod.fst hs.2
    simpa [forwardMap, hz] using hq
  · exact hz

/-! ## The old closed reference set lies inside the regular stable target -/

/-- Source coordinates are `(R,(Z,rho))`, with `rho` independent of the
totalized inverse. -/
noncomputable def forwardSlow (h : ℝ) (p : Slow) : Slow :=
  (p.1, (p.2.1, forwardScalar (2 * h) p.2.1 p.2.2))

noncomputable def liftedBox (a b : ℝ) : Set Slow :=
  Icc (sqrt a) (2 * sqrt b) ×ˢ
    (Icc (-2 : ℝ) 2 ×ˢ Icc (1 / 2 : ℝ) 2)

noncomputable def liftedReference (h a b : ℝ) : Set Slow :=
  liftedBox a b ∩ {p | 0 ≤ (forwardSlow h p).2.2 ∧
    a * (2 * p.2.2) ≤ p.1 ^ 2 ∧ p.1 ^ 2 ≤ b * (2 * p.2.2)}

theorem forwardSlow_continuous {h} (hh : 0 ≤ h) : Continuous (forwardSlow h) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.sub
    ((continuous_snd.fst.pow 2).mul
      ((continuous_rpow_const (by linarith : 0 ≤ 2 * h)).comp continuous_snd.snd))))

theorem liftedReference_isCompact {h a b} (hh : 0 ≤ h) :
    IsCompact (liftedReference h a b) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
  exact (isClosed_le continuous_const (forwardSlow_continuous hh).snd.snd).inter
    ((isClosed_le (continuous_const.mul (continuous_const.mul continuous_snd.snd))
      (continuous_fst.pow 2)).inter
      (isClosed_le (continuous_fst.pow 2)
        (continuous_const.mul (continuous_const.mul continuous_snd.snd))))

theorem activeReference_subset_lifted_image {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.activeReference h a b ⊆ forwardSlow h '' liftedReference h a b := by
  intro p hp
  have hb := PrimaryRepresentatives.activeReference_subset_box hh hh1 ha hab hp
  rcases hp with ⟨hR, hT, rho, hA, he, hX⟩
  have hB : 0 < rho := lt_of_lt_of_le (by norm_num) hA.1
  refine ⟨(p.1, (p.2.1, rho)), ⟨⟨hb.1, hb.2.1, hA⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [forwardSlow, he] using hT
    · exact (le_div_iff₀ (by positivity : 0 < 2 * rho)).1 hX.1
    · exact (div_le_iff₀ (by positivity : 0 < 2 * rho)).1 hX.2
  · exact Prod.ext rfl (Prod.ext rfl he)

theorem lifted_image_subset_activeReference {h a b} :
    forwardSlow h '' liftedReference h a b ⊆ PrimaryRepresentatives.activeReference h a b := by
  rintro _ ⟨p, hp, rfl⟩
  have hA : 0 < p.2.2 := lt_of_lt_of_le (by norm_num) hp.1.2.2.1
  refine ⟨(sqrt_nonneg a).trans hp.1.1.1, hp.2.1, p.2.2, hp.1.2.2, rfl, ?_⟩
  exact ⟨(le_div_iff₀ (by positivity : 0 < 2 * p.2.2)).2 hp.2.2.1,
    (div_le_iff₀ (by positivity : 0 < 2 * p.2.2)).2 hp.2.2.2⟩

theorem referenceCompact_eq_lifted_image {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b = forwardSlow h '' liftedReference h a b := by
  apply Subset.antisymm
  · exact closure_minimal (activeReference_subset_lifted_image hh hh1 ha hab)
      (((liftedReference_isCompact hh).image (forwardSlow_continuous hh)).isClosed)
  · exact lifted_image_subset_activeReference.trans subset_closure

theorem referenceCompact_eq_activeReference {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b = PrimaryRepresentatives.activeReference h a b := by
  rw [referenceCompact_eq_lifted_image hh hh1 ha hab]
  exact Subset.antisymm lifted_image_subset_activeReference
    (activeReference_subset_lifted_image hh hh1 ha hab)

noncomputable def stableDomain (h : ℝ) : Set Slow :=
  {p | 0 < p.1 ∧ (p.2.2, p.2.1) ∈ stableTarget (2 * h)}

noncomputable def stableQ (h : ℝ) (p : Slow) : ℝ :=
  (stableInverse (2 * h) (p.2.2, p.2.1)).1

noncomputable def stableEta (h : ℝ) (p : Slow) : ℝ :=
  p.2.1 / stableQ h p ^ CoordinateAlgebra.D h

noncomputable def stableX (h : ℝ) (p : Slow) : ℝ := p.1 ^ 2 / (2 * stableQ h p)

noncomputable def stableInner (h : ℝ) (p : Slow) : ℝ × ℝ := (stableX h p, stableEta h p)

theorem stableQ_spec {h} {p} (hp : p ∈ stableDomain h) :
    0 < stableQ h p ∧ forwardScalar (2 * h) p.2.1 (stableQ h p) = p.2.2 := by
  have hs := stableInverse_spec hp.2
  refine ⟨hs.1.1, ?_⟩
  have hz : (stableInverse (2 * h) (p.2.2, p.2.1)).2 = p.2.1 := by
    simpa [forwardMap] using congrArg (fun x => x.2) hs.2
  have hq := congrArg (fun x => x.1) hs.2
  simpa [forwardMap, hz, stableQ] using hq

theorem stableQ_smoothAt {h} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    {p} (hp : p ∈ stableDomain h) : ContDiffAt ℝ ∞ (stableQ h) p :=
  ((stableInverse_smoothAt (by linarith) (by linarith) hp.2).comp p
    (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)).fst

theorem stableInner_smoothAt {h} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    {p} (hp : p ∈ stableDomain h) : ContDiffAt ℝ ∞ (stableInner h) p := by
  have hq := stableQ_smoothAt hh hh1 hp
  have hA := (stableQ_spec hp).1
  exact ((contDiffAt_fst.pow 2).div (contDiffAt_const.mul hq) (by positivity)).prodMk
    (contDiffAt_snd.fst.div (hq.rpow_const_of_ne hA.ne')
      (rpow_pos_of_pos hA _).ne')

theorem stableQ_eq_chartQ {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : 0 < p.2.2) : stableQ h p = SimilarityHomogeneity.chartQ h p := by
  unfold stableQ
  rw [stableInverse_eq_inverseMap (by linarith) (by linarith) hp]
  rfl

theorem stableInner_eq_chartInner {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : 0 < p.2.2) : stableInner h p = SimilarityHomogeneity.chartInner h p := by
  apply Prod.ext
  · change p.1 ^ 2 / (2 * stableQ h p) = (p.1 ^ 2 / 2) / SimilarityHomogeneity.chartQ h p
    rw [stableQ_eq_chartQ hh hh1 hp]
    ring
  · change p.2.1 / stableQ h p ^ CoordinateAlgebra.D h =
      p.2.1 / SimilarityHomogeneity.chartQ h p ^ ((1 - 2 * h) / 2)
    rw [stableQ_eq_chartQ hh hh1 hp, show CoordinateAlgebra.D h = (1 - 2 * h) / 2 by
      unfold CoordinateAlgebra.D; ring]

theorem referenceCompact_subset_stableDomain {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b ⊆ stableDomain h := by
  intro p hp
  have hR := PrimaryRepresentatives.referenceCompact_radius_pos hh hh1 ha hab hp
  rw [referenceCompact_eq_activeReference hh hh1 ha hab] at hp
  obtain ⟨_, hT, rho, hB, he, _⟩ := hp
  have hA : 0 < rho := lt_of_lt_of_le (by norm_num) hB.1
  refine ⟨hR, ⟨(rho, p.2.1), ⟨hA, ?_⟩, Prod.ext he rfl⟩⟩
  have hm := scalarSlope_lower_of_nonnegative (show 0 ≤ 2 * h by linarith) hA
    (show 0 ≤ forwardScalar (2 * h) p.2.1 rho by rwa [he])
  linarith

theorem stableQ_bounds_reference {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.referenceCompact h a b) :
    stableQ h p ∈ Icc (1 / 2 : ℝ) 2 ∧ stableX h p ∈ Icc a b := by
  rw [referenceCompact_eq_activeReference hh hh1 ha hab] at hp
  obtain ⟨_, hT, rho, hB, he, hX⟩ := hp
  have hA : 0 < rho := lt_of_lt_of_le (by norm_num) hB.1
  have hm := scalarSlope_lower_of_nonnegative (show 0 ≤ 2 * h by linarith) hA
    (show 0 ≤ forwardScalar (2 * h) p.2.1 rho by rwa [he])
  have hq := congrArg (fun x => x.1)
    (stableInverse_forwardMap (by linarith : 0 ≤ 2 * h) (by linarith : 2 * h ≤ 1) (⟨hA, by dsimp; linarith⟩ : (rho, p.2.1) ∈ stableSource (2 * h)))
  rw [(Prod.ext he rfl : forwardMap (2 * h) (rho, p.2.1) = (p.2.2, p.2.1))] at hq
  change stableQ h p = rho at hq
  simpa [stableX, hq] using And.intro hB hX

theorem stableEta_mem_reference {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.referenceCompact h a b) : stableEta h p ∈ Icc (-1) 1 := by
  have hd := referenceCompact_subset_stableDomain hh hh1 ha hab hp
  have hq := stableQ_spec hd
  have ht := (PrimaryRepresentatives.referenceCompact_subset_box hh hh1 ha hab hp).2.2.1
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (show stableEta h p ^ 2 ≤ 1 by
      rw [(fun {h : ℝ} {p : Slow} (hp : p ∈ stableDomain h) ↦ show stableEta h p ^ 2 = p.2.1 ^ 2 * stableQ h p ^ (2 * h) / stableQ h p by
          have hq := (stableQ_spec hp).1
          unfold stableEta
          rw [div_pow, ← rpow_mul_natCast hq.le,
            show CoordinateAlgebra.D h * (2 : ℕ) = 1 - 2 * h by unfold CoordinateAlgebra.D; ring,
            rpow_sub hq, rpow_one]
          field_simp) hd]
      apply (div_le_one hq.1).2
      dsimp [forwardScalar] at hq
      linarith [hq.2]))

/-- An open stable-branch neighborhood with fixed radial and similarity
coordinate bounds. Its positive-time part is the physical domain. -/
noncomputable def boundedDomain (h a b : ℝ) : Set Slow :=
  stableDomain h ∩ {p | stableQ h p ∈ Ioo (1 / 4 : ℝ) 4 ∧ stableX h p ∈ Ioo (a / 2) (2 * b)}

theorem referenceCompact_subset_boundedDomain {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    PrimaryRepresentatives.referenceCompact h a b ⊆ boundedDomain h a b := by
  intro p hp
  have hb := stableQ_bounds_reference hh hh1 ha hab hp
  refine ⟨referenceCompact_subset_stableDomain hh hh1 ha hab hp, ?_, ?_⟩
  · exact ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩
  · exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- Three-mesh open box; the actual enlarged support uses two meshes. -/
noncomputable def openGrid (n : ℕ) (k : SlotColoring.Grid) : Set Slow :=
  let s := SquaredPartition.nativeSpacing n
  Ioo (s * (k 0 : ℝ) - 3 * s) (s * (k 0 : ℝ) + 3 * s) ×ˢ
    (Ioo (s * (k 1 : ℝ) - 3 * s) (s * (k 1 : ℝ) + 3 * s) ×ˢ
      Ioo (s * (k 2 : ℝ) - 3 * s) (s * (k 2 : ℝ) + 3 * s))

noncomputable def positiveCell (n : ℕ) (k : SlotColoring.Grid) : Set Slow :=
  openGrid n k ∩ positiveTime

theorem positiveCell_open n k : IsOpen (positiveCell n k) :=
  (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter positiveTime_open

theorem positiveCell_convex n k : Convex ℝ (positiveCell n k) :=
  ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).inter positiveTime_convex

theorem gridBox_two_subset_openGrid {n} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    PrimaryRepresentatives.gridBox n k 2 ⊆ openGrid n k := by
  intro p hp
  have hs := SquaredPartition.nativeSpacing_pos hn
  have hc (j : Fin 3) : SquaredPartition.nativeSpacing n * (k j : ℝ) - 3 * SquaredPartition.nativeSpacing n <
      PrimaryRepresentatives.position p j ∧
      PrimaryRepresentatives.position p j <
        SquaredPartition.nativeSpacing n * (k j : ℝ) + 3 * SquaredPartition.nativeSpacing n := by
    have hj := abs_le.1 (hp j)
    constructor <;> linarith [hj.1, hj.2]
  exact ⟨hc 0, hc 1, hc 2⟩

theorem representative_mem_cell K L :
    representative K L ∈ positiveCell L.val.1 L.val.2 := by
  have hs := SquaredPartition.nativeSpacing_pos L.property.1
  have hr := PrimaryRepresentatives.nativeMask_tsupport_subset L.property.1 L.val.2
    (representative_mem_tsupport K L)
  refine ⟨gridBox_two_subset_openGrid L.property.1 L.val.2 (fun j => ?_), representative_time_pos K L⟩
  exact (hr j).trans (by linarith)

theorem enlarged_positive_subset_cell {n} (hn : 1 ≤ n) (k : SlotColoring.Grid) :
    PrimaryRepresentatives.gridBox n k 2 ∩ positiveTime ⊆ positiveCell n k :=
  fun _ hp => ⟨gridBox_two_subset_openGrid hn k hp.1, hp.2⟩

noncomputable def cellBound (b : ℝ) : ℝ := max (2 * sqrt b + 1) 3

theorem baseChart_norm_bound {a b} (ha : 0 < a) {p : Slow}
    (hp : p ∈ PrimaryRepresentatives.baseChart a b) :
    sqrt a / 2 ≤ p.1 ∧ ‖p‖ ≤ cellBound b := by
  refine ⟨hp.1.1.le, ?_⟩
  change max |p.1| (max |p.2.1| |p.2.2|) ≤ cellBound b
  rw [abs_of_pos ((half_pos (sqrt_pos.2 ha)).trans hp.1.1 : 0 < p.1)]
  apply max_le
  · exact hp.1.2.le.trans (le_max_left _ _)
  · apply max_le
    · exact (abs_le.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩).trans (le_max_right _ _)
    · apply le_trans _ (le_max_right _ _)
      exact abs_le.2 ⟨by linarith [hp.2.2.1], hp.2.2.2.le⟩

/-- The same positive representative and a convex open domain work for
every positive-time point in its enlarged two-mesh box. All coordinate
range constants are uniform as time approaches zero. -/
theorem exists_positive_reference_charts {h a b} (hh : 0 < h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ N, ∀ L, N ≤ L.val.1 →
      IsOpen (positiveCell L.val.1 L.val.2) ∧ Convex ℝ (positiveCell L.val.1 L.val.2) ∧
      representative (PrimaryRepresentatives.referenceCompact h a b) L ∈ positiveCell L.val.1 L.val.2 ∧
      PrimaryRepresentatives.gridBox L.val.1 L.val.2 2 ∩ positiveTime ⊆ positiveCell L.val.1 L.val.2 ∧
      ∀ p ∈ positiveCell L.val.1 L.val.2,
        0 < p.1 ∧ sqrt a / 2 ≤ p.1 ∧ ‖p‖ ≤ cellBound b ∧ 0 < p.2.2 ∧
          SimilarityHomogeneity.chartQ h p ∈ Ioo (1 / 4 : ℝ) 4 ∧
          SimilarityHomogeneity.chartX h p ∈ Ioo (a / 2) (2 * b) := by
  obtain ⟨N, hN⟩ := (fun {K U : Set Slow} (hK : IsCompact K)
      (hU : IsOpen U) (hKU : K ⊆ U) ↦ show ∃ N, ∀ L : ActiveLabel K, N ≤ L.val.1 → positiveCell L.val.1 L.val.2 ⊆ U by
      obtain ⟨r, hr, hB⟩ := hK.exists_cthickening_subset_open hU hKU
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (show Tendsto (fun n => 4 * SquaredPartition.nativeSpacing n) atTop (𝓝 0) by
          have h := PrimaryRepresentatives.grid_mesh_tendsto_zero.const_mul (4 / 3 : ℝ)
          convert! h using 1
          · grind [SquaredPartition.nativeSpacing]
          · norm_num)).2 r hr)
      refine ⟨N, fun L hL p hp => hB ?_⟩
      apply Metric.mem_cthickening_of_dist_le p (representative K L) r K (representative_mem K L)
      have h0 := PrimaryRepresentatives.nativeMask_tsupport_subset L.property.1 L.val.2
        (representative_mem_tsupport K L)
      simpa [dist_eq_norm] using (show ‖p - representative K L‖ ≤ 4 * SquaredPartition.nativeSpacing L.val.1 by
          simpa [show (3 : ℝ) + 1 = 4 by norm_num] using (PrimaryRepresentatives.gridBox_distance ((fun n k ↦ show openGrid n k ⊆ PrimaryRepresentatives.gridBox n k 3 by
              intro p hp j
              have hj : (SquaredPartition.nativeSpacing n * (k j : ℝ) - 3 * SquaredPartition.nativeSpacing n <
                  PrimaryRepresentatives.position p j) ∧
                  PrimaryRepresentatives.position p j <
                    SquaredPartition.nativeSpacing n * (k j : ℝ) + 3 * SquaredPartition.nativeSpacing n := by
                fin_cases j
                · exact hp.1
                · exact hp.2.1
                · exact hp.2.2
              exact abs_le.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩) _ _ hp.1) h0)).trans (hN _ hL).le)
    (PrimaryRepresentatives.referenceCompact_isCompact hh.le hh1 ha hab)
    (((fun {h : ℝ} hh (hh1 : h ≤ 1 / 2) ↦ show IsOpen (boundedDomain h a b) by
        apply isOpen_iff_mem_nhds.2
        intro p hp
        have hq := (stableQ_smoothAt hh hh1 hp.1).continuousAt.eventually
          (isOpen_Ioo.mem_nhds hp.2.1)
        have hX := (stableInner_smoothAt hh hh1 hp.1).fst.continuousAt.eventually
          (isOpen_Ioo.mem_nhds hp.2.2)
        filter_upwards [((((isOpen_lt continuous_const continuous_fst).inter
            ((stableTarget_open (2 * h)).preimage (continuous_snd.snd.prodMk continuous_snd.fst)) : IsOpen (stableDomain h))).mem_nhds hp.1), hq, hX] with x hx hqx hXx
        exact ⟨hx, hqx, hXx⟩) hh.le hh1.le).inter (PrimaryRepresentatives.baseChart_open a b))
    (show PrimaryRepresentatives.referenceCompact h a b ⊆
        boundedDomain h a b ∩ PrimaryRepresentatives.baseChart a b from fun _ hp =>
      ⟨referenceCompact_subset_boundedDomain hh.le hh1 ha hab hp,
        PrimaryRepresentatives.referenceCompact_subset_baseChart hh.le hh1 ha hab hp⟩)
  refine ⟨N, fun L hL => ⟨positiveCell_open _ _, positiveCell_convex _ _,
    representative_mem_cell _ L, enlarged_positive_subset_cell L.property.1 _, ?_⟩⟩
  intro p hp
  have hb := (hN L hL hp).1
  have hA := baseChart_norm_bound ha (hN L hL hp).2
  have hT : 0 < p.2.2 := hp.2
  refine ⟨hb.1.1, hA.1, hA.2, hT, ?_, ?_⟩
  · have hqb := hb.2.1
    rwa [stableQ_eq_chartQ hh hh1 hT] at hqb
  · have he := congrArg Prod.fst (stableInner_eq_chartInner hh hh1 hT)
    change stableX h p = SimilarityHomogeneity.chartX h p at he
    exact he ▸ hb.2.2

/-! ## Compact bounds use the genuine extension, with physical jet equality -/

noncomputable def stablePullback (h exponent : ℝ) (f : (ℝ × ℝ) → ℝ) (p : Slow) : ℝ :=
  stableQ h p ^ exponent * f (stableInner h p)

theorem stablePullback_smoothAt {h} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    exponent {f} {p} (hp : p ∈ stableDomain h)
    (hf : ContDiffAt ℝ ∞ f (stableInner h p)) : ContDiffAt ℝ ∞ (stablePullback h exponent f) p :=
  ((stableQ_smoothAt hh hh1 hp).rpow_const_of_ne (stableQ_spec hp).1.ne').mul
    (hf.comp p (stableInner_smoothAt hh hh1 hp))

/-! ## Compact reference data are transferred only at positive time -/

noncomputable def ActiveLabel.toClosed {K : Set Slow} (L : ActiveLabel K) :
    PrimaryRepresentatives.ActiveLabel K :=
  ⟨L.val, L.property.1, representative K L, representative_mem K L, representative_mem_tsupport K L⟩

@[simp] theorem ActiveLabel.toClosed_val {K} (L : ActiveLabel K) :
    L.toClosed.val = L.val := rfl

/-- The reference functions on the compact closure are explicit extensions.
Only their values at the positive representatives are identified with the
physical data. No equality at zero time is assumed. -/
theorem representative_parameter_bounds {K} (hK : IsCompact K)
    {F Fext} {g gext : Slow → MovingFrameODE.Plane}
    (hF : ContinuousOn Fext K) (hg : ContinuousOn gext K)
    (hR : ∀ p ∈ K, 0 < p.1)
    (hc : ∀ p ∈ K, PrimaryRepresentatives.ReferenceCone (Fext p) (gext p))
    (hFeq : EqOn F Fext (positivePart K)) (hgeq : EqOn g gext (positivePart K)) :
    ∃ M, 1 ≤ M ∧ ∀ L,
      PrimaryRepresentatives.ParameterBounds M (representative K L).1
        (F (representative K L)) (g (representative K L)) := by
  obtain ⟨M, hM, hb⟩ := PrimaryRepresentatives.compact_parameter_bounds hK hF hg hR hc
  refine ⟨M, hM, fun L => ?_⟩
  have hr : representative K L ∈ positivePart K :=
    ⟨representative_mem K L, representative_time_pos K L⟩
  rw [hFeq hr, hgeq hr]
  exact hb _ hr.1

/-- The target-direction margin is transferred from continuous extended
reference data to the actual positive-time target and representative. -/
theorem representative_target_margin {K} (hK : IsCompact K)
    {F Fext} {g gext T Text : Slow → MovingFrameODE.Plane}
    (hF : ContinuousOn Fext K) (hg : ContinuousOn gext K) (hT : ContinuousOn Text K)
    (hc : ∀ p ∈ K, PrimaryRepresentatives.ReferenceCone (Fext p) (gext p))
    (ht : ∀ p ∈ K, PrimaryRepresentatives.TargetCone (Fext p) (gext p) (Text p))
    (hFeq : EqOn F Fext (positivePart K)) (hgeq : EqOn g gext (positivePart K))
    (hTeq : EqOn T Text (positivePart K)) :
    ∃ u eta, 0 < u ∧ 0 < eta ∧ ∃ N,
      ∀ L, N ≤ L.val.1 → ∀ p ∈ positivePart K,
        p ∈ PrimaryRepresentatives.gridBox L.val.1 L.val.2 2 →
          ⟪T p, PrimaryRepresentatives.normalDirection (g (representative K L))⟫_ℝ ≤ -eta ∧
          |PrimaryRepresentatives.c0 (F (representative K L)) (g (representative K L)) *
            ⟪T p, PrimaryRepresentatives.transverseDirection (g (representative K L))⟫_ℝ /
            ⟪T p, PrimaryRepresentatives.normalDirection (g (representative K L))⟫_ℝ| + eta ≤
              PrimaryRepresentatives.slopeRatio u := by
  obtain ⟨u, eta, delta, hu, hC, hA, hb⟩ :=
    PrimaryRepresentatives.compact_mixed_target_margin hK hF hg hT hc ht
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 PrimaryRepresentatives.grid_mesh_tendsto_zero).2 delta hA)
  refine ⟨u, eta, hu, hC, N, fun L hL p hp hB => ?_⟩
  have hr : representative K L ∈ positivePart K :=
    ⟨representative_mem K L, representative_time_pos K L⟩
  have hd : dist p (representative K L) < delta := by
    simpa [dist_eq_norm] using (representative_enlarged_distance K L hB).trans_lt (hN _ hL)
  have hm := hb _ hr.1 p hp.1 hd
  rwa [← hFeq hr, ← hgeq hr, ← hTeq hp] at hm

end NavierStokes.PositiveRepresentatives
