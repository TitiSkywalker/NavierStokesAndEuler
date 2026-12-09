module

public import NavierStokes.RadialModulation
public import NavierStokes.TrueConeLoop
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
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
public import Init.SizeOf
public import Init.Tactics
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.RingTheory.Finiteness.Prod
public import NavierStokes.ParametricRephase
open Real

@[expose] public section

/-!
# Joint periodic primitives and realization of the constructed true-cone loops

The primitives in this file are actual normalized interval integrals. Their
joint smoothness is derived through compact-interval parameter integration.
-/

noncomputable section

namespace NavierStokes.ParametricModulation

open Set Filter MeasureTheory Function
open scoped Topology ContDiff


variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def primitiveFamily (q : P × ℝ → ℝ) (z : P × ℝ) : ℝ :=
  RadialModulation.periodicPrimitive (fun θ => q (z.1, θ)) z.2

def normalizedPrimitiveFamily (q : P × ℝ → ℝ) (z : P × ℝ) : ℝ :=
  RadialModulation.zeroMeanPrimitive (fun θ => q (z.1, θ)) z.2

omit [FiniteDimensional ℝ P] in
theorem source_slice_contDiff
    (q : P × ℝ → ℝ) U
    (hq : ContDiffOn ℝ ∞ q (U ×ˢ (univ : Set ℝ))) p (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun θ => q (p, θ)) := by
  apply hq.comp_contDiff (contDiff_const.prodMk contDiff_id)
  intro θ
  exact ⟨hp, mem_univ θ⟩

/-- A cutoff which equals one around K and vanishes locally outside U. -/
structure CompactCutoff (K U : Set P) where
  value : P → ℝ
  smooth : ContDiff ℝ ∞ value
  neighborhood : Set P
  open_neighborhood : IsOpen neighborhood
  contains : K ⊆ neighborhood
  subset_domain : neighborhood ⊆ U
  one_on : ∀ p ∈ neighborhood, value p = 1
  zero_near : ∀ p, p ∉ U → value =ᶠ[𝓝 p] (fun _ => 0)

/-- A smooth plateau cutoff is constructed from a smooth function supported
exactly on U and its positive minimum over K. -/
theorem exists_compactCutoff (K U : Set P) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    Nonempty (CompactCutoff K U) := by
  obtain ⟨f, hD, hf, hB⟩ := hU.exists_contDiff_support_eq
  have hA : ∀ p, 0 ≤ f p := fun p => (hB (mem_range_self p)).1
  obtain ⟨δ, hδ, hδf⟩ := IsCompact.exists_forall_le' hK hf.continuous.continuousOn (show ∀ p ∈ K, 0 < f p by
      intro p hp
      have hn : f p ≠ 0 := by simpa [← hD, mem_support] using hKU hp
      exact lt_of_le_of_ne (hA p) (Ne.symm hn))
  let O : Set P := {p | δ / 2 < f p}
  let χ : P → ℝ := fun p => smoothTransition ((f p - δ / 4) / (δ / 4))
  have hd4 : 0 < δ / 4 := by positivity
  have hχ : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp ((hf.sub contDiff_const).div_const _)
  have hO : IsOpen O := isOpen_lt continuous_const hf.continuous
  have hKO : K ⊆ O := by grind
  have hOU : O ⊆ U := by grind [mem_support, lt_trans, ne_of_gt]
  have hχone : ∀ p ∈ O, χ p = 1 := by
    intro p hp
    apply smoothTransition.one_of_one_le
    apply (le_div_iff₀ hd4).2
    dsimp [O] at hp
    linarith
  exact ⟨⟨χ, hχ, O, hO, hKO, hOU, hχone, (show ∀ p, p ∉ U → χ =ᶠ[𝓝 p] (fun _ => 0) by
      intro p hp
      have hfp : f p = 0 := by aesop
      have hC : ∀ᶠ y in 𝓝 p, f y < δ / 4 :=
        hf.continuous.continuousAt.eventually (gt_mem_nhds (by simpa [hfp] using hd4))
      filter_upwards [hC] with y hy
      apply smoothTransition.zero_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd4.le)⟩⟩

def centeredSource (f : P × ℝ → ℝ) (m c : P → ℝ) (z : P × ℝ) : ℝ :=
  c z.1 * (f z - m z.1)

def extendedPrimitive {K U : Set P} (χ : CompactCutoff K U)
    (f : P × ℝ → ℝ) (m c : P → ℝ) (z : P × ℝ) : ℝ :=
  χ.value z.1 * normalizedPrimitiveFamily (centeredSource f m c) z

theorem extendedPrimitive_contDiff
    {K U} (χ : CompactCutoff K U) (hU : IsOpen U)
    f (m c : P → ℝ)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ (univ : Set ℝ)))
    (hm : ContDiff ℝ ∞ m) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (extendedPrimitive χ f m c) := by
  exact ((fun {K U : Set P} χ (hU : IsOpen U)
      f (hf : ContDiffOn ℝ ∞ f (U ×ˢ (univ : Set ℝ))) ↦ show ContDiff ℝ ∞ (fun z => χ.value z.1 * f z) by
      apply contDiff_iff_contDiffAt.2
      intro z
      by_cases hz : z.1 ∈ U
      · exact (χ.smooth.contDiffAt.comp z contDiffAt_fst).mul
          (hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
      · have hA : (fun w => χ.value w.1 * f w) =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [(χ.zero_near z.1 hz).comp_tendsto continuous_fst.continuousAt] with w hw
          change χ.value w.1 = 0 at hw
          rw [hw, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hA) χ) hU _ ((fun q U (hU : IsOpen U)
      (hq : ContDiffOn ℝ ∞ q (U ×ˢ (univ : Set ℝ))) ↦ show ContDiffOn ℝ ∞ (normalizedPrimitiveFamily q) (U ×ˢ (univ : Set ℝ)) by
      have hp := (show ContDiffOn ℝ ∞ (primitiveFamily q) (U ×ˢ (univ : Set ℝ)) by
          let F : (P × ℝ) × ℝ → ℝ := fun z => q (z.1.1, z.1.2 * z.2)
          rw [(funext ((fun q z ↦ show primitiveFamily q z = z.2 * intervalIntegral (fun s => q (z.1, z.2 * s)) 0 1 volume by
              have h := intervalIntegral.smul_integral_comp_mul_left
                (fun θ => q (z.1, θ)) z.2 (a := 0) (b := 1)
              simpa [primitiveFamily, RadialModulation.periodicPrimitive, smul_eq_mul,
                mul_zero, mul_one] using h.symm) q) : primitiveFamily q =
              (fun z => z.2 * intervalIntegral (fun s => F (z, s)) 0 1 volume))]
          exact contDiff_snd.contDiffOn.mul (ParametricRephase.intervalIntegral_contDiffOn_of_joint F
              (U ×ˢ (univ : Set ℝ)) (hU.prod isOpen_univ) (hq.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
                  (fun z hz => ⟨hz.1.1, mem_univ _⟩) : ContDiffOn ℝ ∞ F ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))) 0 1 (by norm_num)))
      have hm := ParametricRephase.intervalIntegral_contDiffOn_of_joint
        (primitiveFamily q) U hU hp 0 1 (by norm_num)
      exact hp.sub (hm.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))) _ U hU
    (((hc.comp contDiff_fst).contDiffOn.mul (hf.sub (hm.comp contDiff_fst).contDiffOn) : ContDiffOn ℝ ∞ (centeredSource f m c) (U ×ˢ (univ : Set ℝ)))))

omit [FiniteDimensional ℝ P] in
theorem extendedPrimitive_periodic
    {K U} (χ : CompactCutoff K U)
    f m c
    (hf : ∀ p ∈ U, Continuous (fun θ => f (p, θ)))
    (hper : ∀ p ∈ U, Periodic (fun θ => f (p, θ)) 1)
    (hm : ∀ p ∈ U, intervalIntegral (fun θ => f (p, θ)) 0 1 volume = m p)
    (p : P) : Periodic (fun θ => extendedPrimitive χ f m c (p, θ)) 1 := by
  by_cases hp : p ∈ U
  · have hq : Continuous (fun θ => centeredSource f m c (p, θ)) := by
      change Continuous (fun θ => c p * (f (p, θ) - m p))
      exact continuous_const.mul ((hf p hp).sub continuous_const)
    have hP := (fun q p (hq : Continuous (fun θ => q (p, θ)))
      (hper : Periodic (fun θ => q (p, θ)) 1)
      (hA : intervalIntegral (fun θ => q (p, θ)) 0 1 volume = 0) ↦ show Periodic (fun θ => normalizedPrimitiveFamily q (p, θ)) 1 by
        intro θ
        unfold normalizedPrimitiveFamily RadialModulation.zeroMeanPrimitive
        dsimp
        rw [RadialModulation.periodicPrimitive_periodic _ hq hper hA θ]) _ p hq
      ((fun hf ↦ show Periodic (fun θ => centeredSource f m c (p, θ)) 1 by
          intro θ
          change c p * (f (p, θ + 1) - m p) = c p * (f (p, θ) - m p)
          have h : f (p, θ + 1) = f (p, θ) := hf θ
          rw [h]) (hper p hp))
      ((fun hf
   hm ↦ show intervalIntegral (fun θ => centeredSource f m c (p, θ)) 0 1 volume = 0 by
          change intervalIntegral (fun θ => c p * (f (p, θ) - m p)) 0 1 volume = 0
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1)]
          simp [hm]) (hf p hp) (hm p hp))
    intro θ
    change χ.value p * normalizedPrimitiveFamily (centeredSource f m c) (p, θ + 1) =
      χ.value p * normalizedPrimitiveFamily (centeredSource f m c) (p, θ)
    have h : normalizedPrimitiveFamily (centeredSource f m c) (p, θ + 1) =
        normalizedPrimitiveFamily (centeredSource f m c) (p, θ) := hP θ
    rw [h]
  · have hz : χ.value p = 0 := (χ.zero_near p hp).eq_of_nhds
    intro θ
    simp [extendedPrimitive, hz]

omit [FiniteDimensional ℝ P] in
theorem extendedPrimitive_hasDerivAt
    {K U} (χ : CompactCutoff K U)
    f m c
    (hf : ∀ p ∈ U, Continuous (fun θ => f (p, θ)))
    (p : P) (hp : p ∈ K) θ :
    HasDerivAt (fun s => extendedPrimitive χ f m c (p, s))
      (c p * (f (p, θ) - m p)) θ := by
  simpa [extendedPrimitive, normalizedPrimitiveFamily, centeredSource,
    χ.one_on p (χ.contains hp), one_mul] using ((RadialModulation.zeroMeanPrimitive_hasDerivAt
        (fun θ => centeredSource f m c (p, θ)) (show Continuous (fun θ => centeredSource f m c (p, θ)) by
            change Continuous (fun θ => c p * (f (p, θ) - m p))
            exact continuous_const.mul ((hf p (χ.subset_domain (χ.contains hp))).sub continuous_const)) θ).const_mul (χ.value p))

omit [FiniteDimensional ℝ P] in
theorem extendedPrimitive_zero
    {K U} (χ : CompactCutoff K U)
    f m c (p : P)
    (hf : ∀ θ, f (p, θ) = m p) θ :
    extendedPrimitive χ f m c (p, θ) = 0 := by
  have hq : ∀ θ, centeredSource f m c (p, θ) = 0 := by
    intro s
    simp [centeredSource, hf s, sub_self, mul_zero]
  unfold extendedPrimitive
  rw [(fun q p (hq : ∀ θ, q (p, θ) = 0) θ ↦ show normalizedPrimitiveFamily q (p, θ) = 0 by
      unfold normalizedPrimitiveFamily RadialModulation.zeroMeanPrimitive
        RadialModulation.periodicPrimitive
      simp [hq, intervalIntegral.integral_zero, sub_zero]) _ p hq θ, mul_zero]

/-- The only choice data are the already constructed true-cone loop parameters
and an actual smooth compact-set cutoff. Primitives below are defined by integrals. -/
structure TrueConeRealization (a m p₁ p₂ : P → ℝ) (K B : Set P) where
  choices : TrueConeLoop.FamilyChoices a m p₁ p₂ K B
  cutoff : CompactCutoff K {p | 0 < a p}

theorem exists_trueConeRealization
    a m p₁ p₂ (K B : Set P)
    (hK : IsCompact K) (hB : IsCompact B)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    (haK : ∀ p ∈ K, 0 < a p) (hPK : ∀ p ∈ K, 2 < p₁ p + p₂ p * m p)
    (htrueB : ∀ p ∈ B, 2 < TrueConeLoop.nominalSpeed (a p) (m p)) :
    Nonempty (TrueConeRealization a m p₁ p₂ K B) := by
  obtain ⟨c⟩ := TrueConeLoop.exists_family_choices a m p₁ p₂ hK hB
    ha.continuous hm.continuous hp₁.continuous hp₂.continuous haK hPK htrueB
  obtain ⟨χ⟩ := exists_compactCutoff K {p | 0 < a p} hK
    (isOpen_lt continuous_const ha.continuous) haK
  exact ⟨⟨c, χ⟩⟩

namespace TrueConeRealization

variable {a m p₁ p₂ : P → ℝ} {K B : Set P}

def angularLoop (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  TrueConeLoop.familyA a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

/-- This is the signed loop coordinate `-b_L`, in the convention of TrueConeLoop. -/
def signedAxialLoop (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  TrueConeLoop.familyC a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

def angularPrimitive (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  extendedPrimitive r.cutoff r.angularLoop a (fun _ => -1 / 2)

def axialPrimitive (r : TrueConeRealization a m p₁ p₂ K B) (E : P → ℝ) : P × ℝ → ℝ :=
  extendedPrimitive r.cutoff r.signedAxialLoop (fun p => a p * m p) (-E · / 2)

theorem loop_smooth (r : TrueConeRealization a m p₁ p₂ K B)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂) :
    ContDiffOn ℝ ∞ r.angularLoop ({p | 0 < a p} ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ ∞ r.signedAxialLoop ({p | 0 < a p} ×ˢ (univ : Set ℝ)) :=
  TrueConeLoop.family_joint_contDiffOn a m p₂ r.choices.d r.choices.delta ha hm hp₂
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

omit [FiniteDimensional ℝ P] in
theorem loop_periods_means (r : TrueConeRealization a m p₁ p₂ K B)
    p (hp : 0 < a p) :
    Periodic (fun θ => r.angularLoop (p, θ)) 1 ∧
      Periodic (fun θ => r.signedAxialLoop (p, θ)) 1 ∧
      intervalIntegral (fun θ => r.angularLoop (p, θ)) 0 1 volume = a p ∧
      intervalIntegral (fun θ => r.signedAxialLoop (p, θ)) 0 1 volume = a p * m p := by
  have hA := TrueConeLoop.familyA_eq_constructed a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos p hp
  have hC := TrueConeLoop.familyC_eq_constructed a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos p hp
  have hB := TrueConeLoop.constructed_periodic (a p) (m p) r.choices.d (p₂ p)
    r.choices.delta hp (ne_of_gt r.choices.d_pos) r.choices.delta_pos
  have hD := TrueConeLoop.constructed_means (a p) (m p) r.choices.d (p₂ p)
    r.choices.delta hp (ne_of_gt r.choices.d_pos) r.choices.delta_pos
  change Periodic _ 1 ∧ Periodic _ 1 ∧ _ = _ ∧ _ = _
  simpa only [angularLoop, signedAxialLoop, hA, hC] using
    And.intro hB.1 (And.intro hB.2 hD)

theorem primitives_smooth (r : TrueConeRealization a m p₁ p₂ K B)
    E (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ r.angularPrimitive ∧ ContDiff ℝ ∞ (r.axialPrimitive E) := by
  have hs := r.loop_smooth ha hm hp₂
  have hU : IsOpen {p | 0 < a p} := isOpen_lt continuous_const ha.continuous
  exact ⟨extendedPrimitive_contDiff r.cutoff hU _ _ _ hs.1 ha contDiff_const,
    extendedPrimitive_contDiff r.cutoff hU _ _ _ hs.2 (ha.mul hm) (hE.neg.div_const 2)⟩

theorem primitives_periodic (r : TrueConeRealization a m p₁ p₂ K B)
    E (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) p :
    Periodic (fun θ => r.angularPrimitive (p, θ)) 1 ∧
      Periodic (fun θ => r.axialPrimitive E (p, θ)) 1 := by
  have hs := r.loop_smooth ha hm hp₂
  have hca := fun p hp => (source_slice_contDiff _ _ hs.1 p hp).continuous
  have hcb := fun p hp => (source_slice_contDiff _ _ hs.2 p hp).continuous
  exact ⟨extendedPrimitive_periodic r.cutoff _ _ _ hca
      (fun p hp => (r.loop_periods_means p hp).1)
      (fun p hp => (r.loop_periods_means p hp).2.2.1) p,
    extendedPrimitive_periodic r.cutoff _ _ _ hcb
      (fun p hp => (r.loop_periods_means p hp).2.1)
      (fun p hp => (r.loop_periods_means p hp).2.2.2) p⟩

theorem primitive_derivatives (r : TrueConeRealization a m p₁ p₂ K B)
    E (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) p (hp : p ∈ K) θ :
    HasDerivAt (fun s => r.angularPrimitive (p, s))
        (-(r.angularLoop (p, θ) - a p) / 2) θ ∧
      HasDerivAt (fun s => r.axialPrimitive E (p, s))
        (E p * (-r.signedAxialLoop (p, θ) + a p * m p) / 2) θ := by
  have hs := r.loop_smooth ha hm hp₂
  have hca := fun p hp => (source_slice_contDiff _ _ hs.1 p hp).continuous
  have hcb := fun p hp => (source_slice_contDiff _ _ hs.2 p hp).continuous
  constructor
  · apply (extendedPrimitive_hasDerivAt r.cutoff _ a (fun _ => -1 / 2) hca p hp θ).congr_deriv
    ring
  · apply (extendedPrimitive_hasDerivAt r.cutoff _ (fun p => a p * m p)
      (-E · / 2) hcb p hp θ).congr_deriv
    ring

omit [FiniteDimensional ℝ P] in
theorem boundary_vanishing (r : TrueConeRealization a m p₁ p₂ K B)
    E (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hBK : B ⊆ K) :
    ∃ N, IsOpen N ∧ B ⊆ N ∧ ∀ p ∈ N, ∀ θ,
      r.angularPrimitive (p, θ) = 0 ∧ r.axialPrimitive E (p, θ) = 0 := by
  obtain ⟨N, hN, hBN, hNU, hn⟩ := TrueConeLoop.family_nominal_neighborhood a m p₁ p₂
    r.choices ha.continuous hm.continuous hBK
  refine ⟨N, hN, hBN, ?_⟩
  intro p hp θ
  exact ⟨extendedPrimitive_zero r.cutoff _ _ _ p (fun s => (hn p hp s).1) θ,
    extendedPrimitive_zero r.cutoff _ _ _ p (fun s => (hn p hp s).2) θ⟩

omit [FiniteDimensional ℝ P] in
theorem loop_trueCone (r : TrueConeRealization a m p₁ p₂ K B)
    (hrelaxed : ∀ p ∈ K, TrueConeLoop.nominalSpeed (a p) (m p) <
      ConeAlgebra.coneBound (p₁ p + p₂ p * m p) (p₂ p - p₁ p * m p)) :
    ∀ p ∈ K, ∀ θ, TrueConeLoop.InTrueCone (p₁ p) (p₂ p)
      (r.angularLoop (p, θ)) (r.signedAxialLoop (p, θ)) := by
  intro p hp θ
  exact (TrueConeLoop.family_pointwise_properties a m p₁ p₂ r.choices hrelaxed p hp).2.2.2.2 θ

end TrueConeRealization

section RadialProfiles

abbrev RadialParameter := ℝ × ℝ

/-- Reassociation between slow-parameter/angle coordinates and the radial
modulation module's `(X,η,θ)` coordinates. -/
def asRadialPrimitive (Q : RadialParameter × ℝ → ℝ) : RadialModulation.PrimitiveProfile :=
  fun z => Q ((z.1, z.2.1), z.2.2)

theorem asRadialPrimitive_contDiff
    Q (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (asRadialPrimitive Q) :=
  hQ.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

variable {a m p₁ p₂ : RadialParameter → ℝ} {K B : Set RadialParameter}

def realizedE (r : TrueConeRealization a m p₁ p₂ K B) (E : RadialParameter → ℝ)
    (n X η : ℝ) : ℝ :=
  RadialModulation.modulatedE n (fun X η => E (X, η))
    (asRadialPrimitive r.angularPrimitive) X η

def realizedU (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (n X η : ℝ) : ℝ :=
  RadialModulation.modulatedU n (fun X η => U (X, η))
    (asRadialPrimitive (r.axialPrimitive E)) X η

/-- Smoothness of the realized profiles follows from the constructed integral
primitives, without any primitive-smoothness assumption. -/
theorem realized_profiles_contDiffAt
    (r : TrueConeRealization a m p₁ p₂ K B) E U
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U) n X η (hX : X ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (realizedE r E n)) (X, η) ∧
      ContDiffAt ℝ ∞ (uncurry (realizedU r E U n)) (X, η) := by
  have hA := r.primitives_smooth E ha hm hp₂ hE
  exact ⟨RadialModulation.modulatedE_contDiffAt _ _ n X η hE
      (asRadialPrimitive_contDiff _ hA.1) hX,
    RadialModulation.modulatedU_contDiffAt _ _ n X η hU
      (asRadialPrimitive_contDiff _ hA.2) hX⟩

/-- Every fixed actual η jet is `O(1/n)`, now for the primitives constructed
from the actual TrueConeLoop family, uniformly on arbitrary compact sets. -/
theorem realized_profiles_uniform_eta_jets
    (r : TrueConeRealization a m p₁ p₂ K B) E U
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    KX Kη (hKX : IsCompact KX) (hKη : IsCompact Kη) k :
    ∃ CE CU, 0 ≤ CE ∧ 0 ≤ CU ∧ ∀ n, 1 ≤ n → ∀ X ∈ KX, ∀ η ∈ Kη,
      |iteratedDeriv k (realizedE r E n X) η - iteratedDeriv k (fun e => E (X, e)) η| ≤ CE / n ∧
      |iteratedDeriv k (realizedU r E U n X) η - iteratedDeriv k (fun e => U (X, e)) η| ≤ CU / n := by
  have hC := r.primitives_smooth E ha hm hp₂ hE
  have hA : ∀ X η, Periodic
      (fun θ => asRadialPrimitive r.angularPrimitive (X, η, θ)) 1 :=
    fun X η => (r.primitives_periodic E ha hm hp₂ (X, η)).1
  have hB : ∀ X η, Periodic
      (fun θ => asRadialPrimitive (r.axialPrimitive E) (X, η, θ)) 1 :=
    fun X η => (r.primitives_periodic E ha hm hp₂ (X, η)).2
  obtain ⟨CE, hCE, hbE⟩ := RadialModulation.uniform_modulatedE_eta_jets
    (fun X η => E (X, η)) (asRadialPrimitive r.angularPrimitive)
    hE (asRadialPrimitive_contDiff _ hC.1) hA KX Kη hKX hKη k
  obtain ⟨CU, hCU, hbU⟩ := RadialModulation.uniform_modulatedU_eta_jets
    (fun X η => U (X, η)) (asRadialPrimitive (r.axialPrimitive E))
    hU (asRadialPrimitive_contDiff _ hC.2) hB KX Kη hKX hKη k
  exact ⟨CE, CU, hCE, hCU, fun n hn X hX η hη => ⟨hbE n hn X hX η hη, hbU n hn X hX η hη⟩⟩

theorem theta_derivative_asRadialPrimitive
    (Q : RadialParameter × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q) X η θ :
    HasDerivAt (fun s => Q ((X, η), s))
      (RadialModulation.partialTheta (asRadialPrimitive Q) (X, η, θ)) θ := by
  have hg := (hasDerivAt_const θ X).prodMk ((hasDerivAt_const θ η).prodMk (hasDerivAt_id θ))
  exact (((asRadialPrimitive_contDiff Q hQ).differentiable (by simp) (X, η, θ)).hasFDerivAt).comp_hasDerivAt θ hg

/-- Exact shear identities after composition of the constructed true-cone
loop, its actual integral primitives, and radial modulation. -/
theorem realized_shears_exact
    (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    n X η (hn : n ≠ 0) (hX : X ≠ 0) (hE0 : E (X, η) ≠ 0) (hp : (X, η) ∈ K)
    (haNom : a (X, η) = 1 - 2 * X * deriv (fun x => E (x, η)) X / E (X, η))
    (hbNom : -a (X, η) * m (X, η) = 2 * X * deriv (fun x => U (x, η)) X / E (X, η)) :
    (1 - 2 * X * deriv (realizedE r E n · η) X / realizedE r E n X η =
      r.angularLoop ((X, η), n * log X) -
        2 * X * RadialModulation.partialX (asRadialPrimitive r.angularPrimitive)
          (X, η, n * log X) / n) ∧
    (2 * X * deriv (realizedU r E U n · η) X / realizedE r E n X η =
      (-r.signedAxialLoop ((X, η), n * log X) +
        2 * X * RadialModulation.partialX (asRadialPrimitive (r.axialPrimitive E))
          (X, η, n * log X) / (n * E (X, η))) /
            exp (r.angularPrimitive ((X, η), n * log X) / n)) := by
  have hA := r.primitives_smooth E ha hm hp₂ hE
  have hθ := (fun (X η θ : ℝ) (hp : (X, η) ∈ K) ↦ show RadialModulation.partialTheta (asRadialPrimitive r.angularPrimitive) (X, η, θ) =
   -(r.angularLoop ((X, η), θ) - a (X, η)) / 2 ∧
   RadialModulation.partialTheta (asRadialPrimitive (r.axialPrimitive E)) (X, η, θ) =
   E (X, η) * (-r.signedAxialLoop ((X, η), θ) + a (X, η) * m (X, η)) / 2 by
      have hA := r.primitives_smooth E ha hm hp₂ hE
      have hd := r.primitive_derivatives E ha hm hp₂ (X, η) hp θ
      exact ⟨(theta_derivative_asRadialPrimitive _ hA.1 X η θ).unique hd.1,
        (theta_derivative_asRadialPrimitive _ hA.2 X η θ).unique hd.2⟩) X η (n * log X) hp
  constructor
  · apply RadialModulation.angular_shear_exact _ _ n X η _ hn hX hE0 ((hE.differentiable (by simp) (X, η)).comp X (differentiableAt_id.prodMk (differentiableAt_const η)) : DifferentiableAt ℝ (fun x => E (x, η)) X)
      ((asRadialPrimitive_contDiff _ hA.1).differentiable (by simp) _)
    simpa [RadialModulation.phasePoint, haNom] using hθ.1
  · apply RadialModulation.axial_shear_exact _ _ _ _ n X η _ hn hX hE0 ((hU.differentiable (by simp) (X, η)).comp X (differentiableAt_id.prodMk (differentiableAt_const η)) : DifferentiableAt ℝ (fun x => U (x, η)) X)
      ((asRadialPrimitive_contDiff _ hA.2).differentiable (by simp) _)
    change RadialModulation.partialTheta (asRadialPrimitive (r.axialPrimitive E))
      (X, η, n * log X) = _
    rw [hθ.2, ← hbNom]
    ring

end RadialProfiles

end NavierStokes.ParametricModulation
