module

public import NavierStokes.WaveEnvelopeTransport
public import NavierStokes.LabelSumBounds
public import NavierStokes.ParticularWaveAssembly
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra

@[expose] public section

/-!
# Whole-lift bounds from the actual native copies

The copy meeting a point is allowed to depend on both the band and the point.
Closed, locally finite support cells give a genuine zero germ on their
complement, including all derivatives.  Constants in the native estimates
are chosen before the band, copy, and evaluation point.

The Gaussian error is assembled as the sum of cutoff-derivative terms plus
one uncovered-source term.  In particular, the source is never summed once
for every inactive copy.
-/

noncomputable section

namespace NavierStokes.PeriodizedWaveBounds

open Set Function Filter WeightedClasses
open scoped Topology ContDiff BigOperators

section LocalGluing

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

/-- Closed support cells, with a unique cell at a point.  Neither a finite
index set nor one cell covering the whole strip is required. -/
structure Cells (D : Type*) [TopologicalSpace D] (I : Type*) where
  carrier : ℕ → I → Set D
  closed : ∀ n i, IsClosed (carrier n i)
  locallyFinite : ∀ n, LocallyFinite (carrier n)
  unique : ∀ n i j x, x ∈ carrier n i → x ∈ carrier n j → i = j

/-- Native estimates on the actual functions.  Smoothness is local at the
closed support cell; no continuation of the uncut function around the torus
is imposed.  The weight is evaluated at the actual global point. -/
structure LocalJets (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    (K : ℕ → I → Set D) (f : ℕ → I → D → E) : Prop where
  smooth : ∀ n i x, x ∈ s.domain → x ∈ K n i → ContDiffAt ℝ ∞ (f n i) x
  bounds : ∀ m, ∃ C, 0 ≤ C ∧ ∃ p,
    ∀ n i x, x ∈ s.domain → x ∈ K n i → ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n i) x‖ ≤ majorant s w α C p n x

theorem jets_eq_of_germ {f g : D → E} {x} (h : f =ᶠ[𝓝 x] g) m :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  simpa [iteratedFDerivWithin_univ] using (show f =ᶠ[𝓝[univ] x] g by simpa [nhdsWithin_univ] using h).iteratedFDerivWithin_eq h.self_of_nhds m

/-- The actual locally finite copy sum.  Local finiteness is proved from
support cells below; it is not encoded by replacing the sum with a selector. -/
noncomputable def copySum (f : I → D → E) (x : D) : E := ∑' i, f i x

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem zero_germ_of_support {K} (hK : IsClosed K) {f : D → E}
    (hf : support f ⊆ K) {x} (hx : x ∉ K) : f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  exact hy (hf hne)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem copySum_germ (K : Cells D I) n (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) {i} {x}
    (hx : x ∈ K.carrier n i) : copySum f =ᶠ[𝓝 x] f i := by
  have hn := (K.locallyFinite n).iInter_compl_mem_nhds (K.closed n) x
  filter_upwards [hn] with y hy
  apply tsum_eq_single i
  intro j hji
  by_contra hne
  exact (mem_iInter₂.1 hy j (fun hxj => hji (K.unique n j i x hxj hx) : x ∉ K.carrier n j)) (hs j hne)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem copySum_zero_germ (K : Cells D I) n (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) {x}
    (hx : ∀ i, x ∉ K.carrier n i) : copySum f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [((K.locallyFinite n).iInter_compl_mem_nhds (K.closed n) x)] with y hy
  simp [copySum, (show ∀ i, f i y = 0 by
      intro i
      by_contra hne
      exact (mem_iInter₂.1 hy i (hx i)) (hs i hne)), tsum_zero]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem copySum_eventually_finite (K : Cells D I) n (f : I → D → E)
    (hs : ∀ i, support (f i) ⊆ K.carrier n i) x :
    ∃ J, copySum f =ᶠ[𝓝 x] fun y => ∑ i ∈ J, f i y := by
  obtain ⟨U, hU, hA⟩ := K.locallyFinite n x
  refine ⟨hA.toFinset, ?_⟩
  filter_upwards [hU] with y hy
  apply tsum_eq_sum
  intro i hi
  by_contra hne
  apply hi
  exact hA.mem_toFinset.2 ⟨y, hs i hne, hy⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem copySum_translate (f : I → D → E) (T : D → D) (e : I ≃ I)
    (h : ∀ i x, f (e i) (T x) = f i x) x :
    copySum f (T x) = copySum f x := by
  unfold copySum
  calc
    _ = ∑' i, f (e i) (T x) := (e.tsum_eq (f · (T x))).symm
    _ = _ := tsum_congr (h · x)

/-- Only the primitive source is estimated on the uncovered set.  This is
useful when coverage gives a small tail instead of an identically zero one. -/
structure ComplementJets (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    (K : ℕ → I → Set D) (f : ℕ → D → E) : Prop where
  smooth : ∀ n x, x ∈ s.domain → (∀ i, x ∉ K n i) → ContDiffAt ℝ ∞ (f n) x
  bounds : ∀ m, ∃ C, 0 ≤ C ∧ ∃ p,
    ∀ n x, x ∈ s.domain → (∀ i, x ∉ K n i) → ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ majorant s w α C p n x

theorem majorant_mono_constant s w α
    {C B} (hCB : C ≤ B) p n (x : D) (hw : 0 ≤ w n x) :
    majorant s w α C p n x ≤ majorant s w α B p n x := by grind [majorant, mul_assoc, mul_le_mul_of_nonneg_right, mul_nonneg, Real.rpow_pos_of_pos, s.epsilon_pos, pow_nonneg, s.growth_nonneg]

theorem memClass_of_local_and_complement_germs
    {s} {w} {α}
    {K} {f : ℕ → I → D → E} {f₀ F}
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hlocal : LocalJets s w α K f) (houtside : ComplementJets s w α K f₀)
    (hactive : ∀ n i x, x ∈ s.domain → x ∈ K n i → F n =ᶠ[𝓝 x] f n i)
    (hinactive : ∀ n x, x ∈ s.domain → (∀ i, x ∉ K n i) → F n =ᶠ[𝓝 x] f₀ n) :
    MemClass s w α F := by
  refine ⟨hw, ?_, ?_⟩
  · intro n
    apply s.isOpen_domain.contDiffOn_iff.2
    intro x hx
    by_cases h : ∃ i, x ∈ K n i
    · obtain ⟨i, hi⟩ := h
      exact (hlocal.smooth n i x hx hi).congr_of_eventuallyEq (hactive n i x hx hi)
    · exact (houtside.smooth n x hx (not_exists.1 h)).congr_of_eventuallyEq
        (hinactive n x hx (not_exists.1 h))
  · intro m
    obtain ⟨C, hC, p, hB⟩ := hlocal.bounds m
    obtain ⟨C₀, hC₀, p₀, hB₀⟩ := houtside.bounds m
    refine ⟨C + C₀, add_nonneg hC hC₀, max p p₀, ?_⟩
    intro n x hx j hj
    by_cases h : ∃ i, x ∈ K n i
    · obtain ⟨i, hi⟩ := h
      rw [jets_eq_of_germ (hactive n i x hx hi) j]
      exact (hB n i x hx hi j hj).trans
        ((majorant_mono_degree s w α hC (le_max_left _ _) n x (hw n x hx)).trans
          (majorant_mono_constant s w α (le_add_of_nonneg_right hC₀) _ n x (hw n x hx)))
    · rw [jets_eq_of_germ (hinactive n x hx (not_exists.1 h)) j]
      exact (hB₀ n x hx (not_exists.1 h) j hj).trans
        ((majorant_mono_degree s w α hC₀ (le_max_right _ _) n x (hw n x hx)).trans
          (majorant_mono_constant s w α (le_add_of_nonneg_left hC) _ n x (hw n x hx)))

end LocalGluing

section UniformLabels

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L I : Type*}

/-- Native bounds uniform also in an external spatial label.  The lattice
copy remains a separate index, so overlap among different labels is not
mistaken for disjointness of copies of one label. -/
structure UniformLocalJets (s : StripData D) (w : L → ℕ → D → ℝ) (α : ℝ)
    (K : L → ℕ → I → Set D) (f : L → ℕ → I → D → E) : Prop where
  smooth : ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ContDiffAt ℝ ∞ (f l n i) x
  bounds : ∀ m, ∃ C, 0 ≤ C ∧ ∃ p,
    ∀ l n i x, x ∈ s.domain → x ∈ K l n i → ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (f l n i) x‖ ≤ majorant s (w l) α C p n x

theorem UniformLocalJets.each {s} {w} {α}
    {K} {f : L → ℕ → I → D → E}
    (hf : UniformLocalJets s w α K f) l : LocalJets s (w l) α (K l) (f l) := by
  refine ⟨hf.smooth l, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, hb l⟩

theorem uniformClass_of_local_germs {s} {w} {α}
    {K} {f : L → ℕ → I → D → E} {F}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x) (hj : UniformLocalJets s w α K f)
    (hcover : ∀ l n x, x ∈ s.domain →
      (∃ i, x ∈ K l n i ∧ F l n =ᶠ[𝓝 x] f l n i) ∨ F l n =ᶠ[𝓝 x] fun _ => 0) :
    LabelSumBounds.UniformClass s w α F := by
  refine ⟨hw, fun l => ((fun {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
      {K : ℕ → I → Set D} {f : ℕ → I → D → E} {F : ℕ → D → E}
      (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) (hA : LocalJets s w α K f)
      (hcover : ∀ n x, x ∈ s.domain →
        (∃ i, x ∈ K n i ∧ F n =ᶠ[𝓝 x] f n i) ∨ F n =ᶠ[𝓝 x] fun _ => 0) ↦ show MemClass s w α F by
      refine ⟨hw, ?_, ?_⟩
      · intro n
        apply s.isOpen_domain.contDiffOn_iff.2
        intro x hx
        rcases hcover n x hx with ⟨i, hxi, hg⟩ | hg
        · exact (hA.smooth n i x hx hxi).congr_of_eventuallyEq hg
        · exact contDiffAt_const.congr_of_eventuallyEq hg
      · intro m
        obtain ⟨C, hC, p, hB⟩ := hA.bounds m
        refine ⟨C, hC, p, ?_⟩
        intro n x hx j hj
        rcases hcover n x hx with ⟨i, hxi, hg⟩ | hg
        · rw [jets_eq_of_germ hg j]
          exact hB n i x hx hxi j hj
        · simp [jets_eq_of_germ hg j, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
          exact majorant_nonneg s w α hC p n x (hw n x hx)) (hw l) (hj.each l) (hcover l)).smooth, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hj.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro l n x hx j hjm
  rcases hcover l n x hx with ⟨i, hi, hg⟩ | hg
  · rw [jets_eq_of_germ hg j]
    exact hb l n i x hx hi j hjm
  · simp_all [jets_eq_of_germ hg j, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, jets_eq_of_germ, majorant_nonneg]

theorem copySum_uniformClass {s} {w} {α}
    (K : L → Cells D I) {f : L → ℕ → I → D → E}
    (hw : ∀ l n x, x ∈ s.domain → 0 ≤ w l n x)
    (hs : ∀ l n i, support (f l n i) ⊆ (K l).carrier n i)
    (hj : UniformLocalJets s w α (fun l => (K l).carrier) f) :
    LabelSumBounds.UniformClass s w α (fun l n => copySum (f l n)) := uniformClass_of_local_germs hw hj (fun l n x _ => (fun (K : Cells D I) (n : ℕ) (f : I → D → E)
      (hs : ∀ i, support (f i) ⊆ K.carrier n i) (x : D) ↦ show (∃ i, x ∈ K.carrier n i ∧ copySum f =ᶠ[𝓝 x] f i) ∨
        copySum f =ᶠ[𝓝 x] fun _ => 0 by
      by_cases h : ∃ i, x ∈ K.carrier n i
      · obtain ⟨i, hi⟩ := h
        exact Or.inl ⟨i, hi, copySum_germ K n f hs hi⟩
      · exact Or.inr (copySum_zero_germ K n f hs (not_exists.1 h))) (K l) n (f l n) (hs l n) x)

end UniformLabels

section NativeCells

open CommonCoverSolve TorusInverse TorusAverages

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def nativeCell (g : Geometry) (K : Set Plane) (k : Frequency) : Set (P × Plane) :=
  {z | g.coordinates k z.2 ∈ K}

omit [NormedSpace ℝ P] in
theorem nativeCell_closed g {K} (hK : IsClosed K) k :
    IsClosed (nativeCell (P := P) g K k) :=
  hK.preimage ((g.coordinates_contDiff k).continuous.comp continuous_snd)

omit [NormedSpace ℝ P] in
/-- Compact native cells have a locally finite family of all lattice copies.
This applies to a rectangle as well as the actual closed cutoff support. -/
theorem nativeCell_locallyFinite g {K} (hK : IsCompact K) :
    LocallyFinite (nativeCell (P := P) g K) := by
  let κ : Plane → ℝ := K.indicator (fun _ => 1)
  intro z
  obtain ⟨s, hs⟩ := g.finite_copy_cutoffs (HasCompactSupport.intro' (K := K) hK hK.isClosed (fun z hz => by simp [κ, hz]) : HasCompactSupport κ) (‖z.2‖ + 1)
  refine ⟨{y | ‖y.2‖ < ‖z.2‖ + 1},
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by simp), ?_⟩
  apply s.finite_toSet.subset
  intro k hk
  obtain ⟨y, hy, hA⟩ := hk
  by_contra hB
  have hh := hs y.2 hA.le k hB
  change g.coordinates k y.2 ∈ K at hy
  simp [κ, hy] at hh

noncomputable def nativeCells (g : ℕ → Geometry) (K : ℕ → Set Plane)
    (hK : ∀ n, IsCompact (K n))
    (hinj : ∀ n, InjOn quotientPoint (((g n).center + (g n).basis ·) '' K n)) :
    Cells (P × Plane) Frequency where
  carrier n := nativeCell (g n) (K n)
  closed n := nativeCell_closed (g n) (hK n).isClosed
  locallyFinite n := nativeCell_locallyFinite (g n) (hK n)
  unique n _ _ _ hi hj := ParticularWaveAssembly.native_copy_unique (g n) (hinj n) hi hj

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem native_cutoff_support g {K} {κ : Plane → ℝ}
    (hκ : support κ ⊆ K) k :
    support (fun z : P × Plane => κ (g.coordinates k z.2)) ⊆ nativeCell g K k :=
  fun _ hx => hκ hx

end NativeCells

section NativeJetOperations

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Type*}

theorem finite_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem bilinear_jet_at (L : E →L[ℝ] F →L[ℝ] G)
    {u} {v} {x : D} (hu : ContDiffAt ℝ ∞ u x)
    (hv : ContDiffAt ℝ ∞ v x) {A B} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {m j} (hj : j ≤ m)
    (hbu : ∀ k ≤ m, ‖iteratedFDeriv ℝ k u x‖ ≤ A)
    (hbv : ∀ k ≤ m, ‖iteratedFDeriv ℝ k v x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y => L (u y) (v y)) x‖ ≤ ‖L‖ * (2 : ℝ) ^ m * A * B := by
  obtain ⟨U, hU, huU⟩ := hu.contDiffOn (finite_le_infty j) (by simp)
  obtain ⟨V, hV, hvV⟩ := hv.contDiffOn (finite_le_infty j) (by simp)
  obtain ⟨O, hC, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hU hV)
  exact (JetBounds.norm_iteratedFDeriv_bilinear_le_on L hO
      (huU.mono (hC.trans inter_subset_left))
      (hvV.mono (hC.trans inter_subset_right)) hxO (le_refl (j : WithTop ℕ∞))).trans (by
    calc
      _ ≤ ‖L‖ * ((2 : ℝ) ^ m * A * B) := mul_le_mul_of_nonneg_left (show (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
      ‖iteratedFDeriv ℝ k u x‖ * ‖iteratedFDeriv ℝ (j - k) v x‖) ≤ (2 : ℝ) ^ m * A * B by
          calc
            _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * A * B := by
              apply Finset.sum_le_sum
              intro k hk
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hbu k ((Nat.le_of_lt_succ (Finset.mem_range.1 hk) : k ≤ j).trans hj)) (Nat.cast_nonneg _))
                (hbv (j - k) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) hA)
            _ = (2 : ℝ) ^ j * A * B := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              rw [(show (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) = (2 : ℝ) ^ j by exact_mod_cast Nat.sum_range_choose j)]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA) hB) (norm_nonneg L)
      _ = _ := by ring)

namespace LocalJets

variable {s : StripData D} {w v : ℕ → D → ℝ} {α β : ℝ}
  {K : ℕ → I → Set D} {f g : ℕ → I → D → E}

theorem of_memClass {f₀ : ℕ → D → E} (hf : MemClass s w α f₀) :
    LocalJets s w α K (fun n _ => f₀ n) := by
  refine ⟨fun n _ x hx _ => (hf.smooth n).contDiffAt (s.isOpen_domain.mem_nhds hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun n _ x hx _ j hj => hb n x hx j hj⟩

theorem map (hf : LocalJets s w α K f) (L : E →L[ℝ] F) :
    LocalJets s w α K (fun n i x => L (f n i x)) := by
  refine ⟨fun n i x hx hi => L.contDiff.contDiffAt.comp x (hf.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, p, ?_⟩
  intro n i x hx hi j hj
  change ‖iteratedFDeriv ℝ j (L ∘ f n i) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left ((hf.smooth n i x hx hi).of_le (finite_le_infty j)) le_rfl]
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (f n i) x‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * majorant s w α C p n x := mul_le_mul_of_nonneg_left (hb n i x hx hi j hj) (norm_nonneg _)
    _ = _ := by unfold majorant; ring

theorem add (hf : LocalJets s w α K f) (hg : LocalJets s w α K g)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x => f n i x + g n i x) := by
  refine ⟨fun n i x hx hi => (hf.smooth n i x hx hi).add (hg.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  refine ⟨A + B, add_nonneg hA hB, p + q, ?_⟩
  intro n i x hx hi j hj
  rw [fun_iteratedFDeriv_add_apply ((hf.smooth n i x hx hi).of_le (finite_le_infty j))
    ((hg.smooth n i x hx hi).of_le (finite_le_infty j))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f n i) x‖ + ‖iteratedFDeriv ℝ j (g n i) x‖ := norm_add_le _ _
    _ ≤ majorant s w α A p n x + majorant s w α B q n x :=
      add_le_add (ha n i x hx hi j hj) (hb n i x hx hi j hj)
    _ ≤ majorant s w α A (p + q) n x + majorant s w α B (p + q) n x :=
      add_le_add (majorant_mono_degree s w α hA (Nat.le_add_right _ _) n x (hw n x hx))
        (majorant_mono_degree s w α hB (Nat.le_add_left _ _) n x (hw n x hx))
    _ = _ := by unfold majorant; ring

theorem bilinear {u} (hf : LocalJets s w α K f)
    (hu : LocalJets s v β K u) (L : E →L[ℝ] F →L[ℝ] G)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hv : ∀ n x, x ∈ s.domain → 0 ≤ v n x) :
    LocalJets s (fun n x => w n x * v n x) (α + β) K
      (fun n i x => L (f n i x) (u n i x)) := by
  refine ⟨fun n i x hx hi => (L.contDiff.contDiffAt.comp x (hf.smooth n i x hx hi)).clm_apply
    (hu.smooth n i x hx hi), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hu.bounds m
  refine ⟨‖L‖ * (2 : ℝ) ^ m * A * B, by positivity, p + q, ?_⟩
  intro n i x hx hi j hj
  calc
    _ ≤ ‖L‖ * (2 : ℝ) ^ m * majorant s w α A p n x * majorant s v β B q n x :=
      bilinear_jet_at L (hf.smooth n i x hx hi) (hu.smooth n i x hx hi)
        (majorant_nonneg s w α hA p n x (hw n x hx))
        (majorant_nonneg s v β hB q n x (hv n x hx)) hj
        (fun k hk => ha n i x hx hi k hk) (fun k hk => hb n i x hx hi k hk)
    _ = (‖L‖ * (2 : ℝ) ^ m) * (majorant s w α A p n x * majorant s v β B q n x) := by ring
    _ = _ := by rw [majorant_mul]; unfold majorant; ring

theorem smul {r : ℕ → I → D → ℝ} (hr : LocalJets s (fun _ _ => 1) 0 K r)
    (hf : LocalJets s w α K f) (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    LocalJets s w α K (fun n i x => r n i x • f n i x) := by
  have h := hr.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ _ _ => zero_le_one) hw
  simp [one_mul, zero_add] at h
  exact h

end LocalJets

end NativeJetOperations

section NativeGaussianEstimates

open GaussianTailFlat

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

end NativeGaussianEstimates

section DifferentialGerms

open HarmonicCalculus LinearWaveResidual
open CurlClassBounds hiding ComplexVector
open ParticularWaveAssembly

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem principal_germ {a b} {p q} {x}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    ε K R F G Φ (Vr Vθ Vz Vf : D → D) :
    LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ a p =ᶠ[𝓝 x]
      LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ b q := by
  filter_upwards [ha, hp, eventually_all.2 (fun i ↦ (along_germ (ha.fun_comp (· i)) Vf))] with y hay hpy hty
  dsimp [comp_def] at hty
  funext i
  simp [LinearWaveResidual.principal, shear, hty, hay, hpy]

theorem remainder_germ {a b} {p q} {x}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    ε K R B F G Φ (Vr Vθ Vz Vf Vs : D → D) :
    remainder ε K R B F G Vr Vθ Vz Vf Vs Φ a p =ᶠ[𝓝 x]
      remainder ε K R B F G Vr Vθ Vz Vf Vs Φ b q := by
  have hr (i : Fin 3) := along_germ (ha.fun_comp (· i)) Vr
  have hz (i : Fin 3) := along_germ (ha.fun_comp (· i)) Vz
  filter_upwards [ha, eventually_all.2 hr, eventually_all.2 hz,
    eventually_all.2 (fun i ↦ (along_germ (ha.fun_comp (· i)) Vs)), eventually_all.2 (fun i ↦ along_germ (hr i) Vr), eventually_all.2 (fun i ↦ along_germ (hz i) Vz),
    along_germ hp Vr, along_germ hp Vz] with y hay hry hzy hsy hA hB hpr hpz
  dsimp [comp_def] at hry hzy hsy hA hB
  funext i
  simp [remainder, slowTransport, baseDerivativeRemainder,
    strippedPressureGradient, viscousRemainder, hry, hzy, hsy, hA, hB, hpr, hpz, hay]

theorem curlCorrection_germ {a b : D → ComplexVector} {x}
    (ha : a =ᶠ[𝓝 x] b) K R Φ Vr Vθ Vz :
    curlRemainder K R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ a) =ᶠ[𝓝 x]
      curlRemainder K R Vr Vθ Vz (coefficient R Vr Vθ Vz Φ b) := by
  filter_upwards [curl_germ (show coefficient R Vr Vθ Vz Φ a =ᶠ[𝓝 x] coefficient R Vr Vθ Vz Φ b by
      filter_upwards [ha] with y hy
      simp [coefficient, hy]) R Vr Vθ Vz] with y hy
  simp [curlRemainder, hy]

theorem potential_germ {a b : D → ComplexVector} {x}
    (ha : a =ᶠ[𝓝 x] b) K R Φ Vr Vθ Vz :
    vectorPotential K R Vr Vθ Vz Φ a =ᶠ[𝓝 x] vectorPotential K R Vr Vθ Vz Φ b := by
  filter_upwards [ha] with y hy
  ext i
  simp [vectorPotential, vectorMode, mode, coefficient, hy]

theorem divergence_germ {a b} {x}
    (ha : a =ᶠ[𝓝 x] b) R (Vr Vθ Vz : D → D) :
    cylindricalDivergence R Vr Vθ Vz a =ᶠ[𝓝 x] cylindricalDivergence R Vr Vθ Vz b := by
  filter_upwards [ha, along_germ (ha.fun_comp (· 0)) Vr,
    along_germ (ha.fun_comp (· 1)) Vθ,
    along_germ (ha.fun_comp (· 2)) Vz] with y hy hr hθ hz
  dsimp [comp_def] at hr hθ hz
  simp [cylindricalDivergence, hr, hθ, hz, hy]

@[simp] theorem normalCoefficient_zero N : normalCoefficient N 0 = 0 := by
  simp [normalCoefficient, normalCross]

@[simp] theorem coefficient_zero R Φ (Vr Vθ Vz : D → D) :
    coefficient R Vr Vθ Vz Φ (fun _ => 0) = fun _ => 0 := by grind [coefficient, normalCoefficient_zero]

@[simp] theorem cylindricalCurl_zero R (Vr Vθ Vz : D → D) :
    cylindricalCurl R Vr Vθ Vz (fun _ => 0) = fun _ => 0 := by
  funext x i
  fin_cases i <;> simp [cylindricalCurl, along]

@[simp] theorem curlRemainder_zero K R (Vr Vθ Vz : D → D) :
    curlRemainder K R Vr Vθ Vz (fun _ => 0) = fun _ => 0 := by grind [curlRemainder, cylindricalCurl_zero, smul_zero]

@[simp] theorem realizedCoefficient_zero K R Φ (Vr Vθ Vz : D → D) :
    realizedCoefficient K R Vr Vθ Vz Φ (fun _ => 0) = fun _ => 0 := by grind [realizedCoefficient, coefficient_zero, curlRemainder_zero, add_zero]

@[simp] theorem vectorPotential_zero K R Φ (Vr Vθ Vz : D → D) :
    vectorPotential K R Vr Vθ Vz Φ (fun _ => 0) = fun _ => 0 := by
  funext x i
  simp [vectorPotential, coefficient_zero, vectorMode, mode]

@[simp] theorem principal_zero ε K R F G Φ (Vr Vθ Vz Vf : D → D) :
    LinearWaveResidual.principal ε K R F G Vr Vθ Vz Vf Φ
      (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext x i
  fin_cases i <;> simp [LinearWaveResidual.principal, shear, along]

@[simp] theorem along_zero (V : D → D) :
    along V (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext x
  simp [along]

@[simp] theorem remainder_zero ε K R B F G Φ (Vr Vθ Vz Vf Vs : D → D) :
    remainder ε K R B F G Vr Vθ Vz Vf Vs Φ
      (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext x i
  fin_cases i <;> simp [remainder, slowTransport, baseDerivativeRemainder,
    strippedPressureGradient, viscousRemainder, angularGenerator, along_zero]

@[simp] theorem linearResidual_zero ε R Vr Vθ Vz Vt
    (B : D → ComplexVector) :
    linearResidual ε R Vr Vθ Vz Vt B (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
  funext x i
  fin_cases i <;> simp [linearResidual, transport, gradient, cylindricalVectorLaplacian,
    cylindricalLaplacian, angularGenerator, along_zero]

@[simp] theorem cylindricalDivergence_zero R (Vr Vθ Vz : D → D) :
    cylindricalDivergence R Vr Vθ Vz (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [cylindricalDivergence]

end DifferentialGerms

section WaveData

open HarmonicCalculus LinearWaveBounds
open CurlClassBounds hiding ComplexVector
open ParticularWaveAssembly

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Local raw copies share one physical carrier and background.  Their
amplitudes and pressures may differ in every copy and need not be periodic. -/
structure CopyData (D I : Type) where
  background : WaveCoefficients D
  amplitude : ℕ → I → D → ComplexVector
  pressure : ℕ → I → D → ℂ
  cutoff : ℕ → I → D → ℝ
  source : ℕ → D → ComplexVector

namespace CopyData

variable (a : CopyData D I)

noncomputable def raw (i : I) : WaveCoefficients D :=
  { a.background with amplitude := fun n => a.amplitude n i
                      pressure := fun n => a.pressure n i }

noncomputable def localized (i : I) : WaveCoefficients D :=
  (a.raw i).withCutoff (a.cutoff · i)

noncomputable def corrected (s : StripData D) (d : GraphDirections D) (i : I) :
    WaveCoefficients D := (a.raw i).corrected s d (a.cutoff · i)

noncomputable def localGood (s : StripData D) (d : GraphDirections D) (n : ℕ) (i : I) :
    D → ComplexVector := (a.raw i).constructedGood s d (a.cutoff · i) n

noncomputable def localTail (d : GraphDirections D) (n : ℕ) (i : I) (x : D) : ComplexVector :=
  d.Dfast (a.cutoff · i) n x • a.amplitude n i x

noncomputable def localGaussian (d : GraphDirections D) (n : ℕ) (i : I) : D → ComplexVector :=
  excludedSlotError d (a.cutoff · i) (a.amplitude · i) a.source n

/-- The single native cutoff is applied before periodization and curl. -/
noncomputable def common : WaveCoefficients D :=
  { a.background with
    amplitude := fun n => copySum (fun i => (a.localized i).amplitude n)
    pressure := fun n => copySum (fun i => (a.localized i).pressure n) }

noncomputable def commonCorrected (s : StripData D) (d : GraphDirections D) :
    WaveCoefficients D := a.common.addAmplitude (a.common.curlCorrection s d)

/-- An actual global good coefficient, assembled from the cutoff-and-curl
formula on each native copy. -/
noncomputable def globalGood (s : StripData D) (d : GraphDirections D) (n : ℕ) :
    D → ComplexVector := copySum (a.localGood s d n)

noncomputable def cutoffSum (n : ℕ) : D → ℝ := copySum (a.cutoff n)

noncomputable def globalTail (d : GraphDirections D) (n : ℕ) : D → ComplexVector :=
  copySum (a.localTail d n)

/-- The shared source occurs once.  This definition also makes sense off
every native patch and preserves the uncovered-source term there. -/
noncomputable def globalGaussian (d : GraphDirections D) (n : ℕ) (x : D) : ComplexVector :=
  a.globalTail d n x + (1 - a.cutoffSum n x) • a.source n x

theorem localGaussian_eq d n i x :
    a.localGaussian d n i x = a.localTail d n i x + (1 - a.cutoff n i x) • a.source n x := rfl

attribute [local simp] WaveCoefficients.withCutoff

omit [NormedSpace ℝ D] in
theorem common_amplitude_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    n {i} {x} (hx : x ∈ K.carrier n i) :
    a.common.amplitude n =ᶠ[𝓝 x] (a.localized i).amplitude n := by
  apply copySum_germ K n _ _ hx
  intro j y hy
  apply hs n j
  intro he
  exact hy (by simp [localized, he])

omit [NormedSpace ℝ D] in
theorem common_pressure_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    n {i} {x} (hx : x ∈ K.carrier n i) :
    a.common.pressure n =ᶠ[𝓝 x] (a.localized i).pressure n := by
  apply copySum_germ K n _ _ hx
  intro j y hy
  apply hs n j
  intro he
  exact hy (by simp [localized, raw, he])

theorem commonCorrected_amplitude_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d n {i} {x}
    (hx : x ∈ K.carrier n i) :
    (a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] (a.corrected s d i).amplitude n :=
  realizedCoefficient_germ (a.common_amplitude_germ K hs n hx) (a.background.frequency n)
    (a.background.radius n) (d.radialField n) (fun _ => d.angular)
    (d.axialField s n) (a.background.phase n)

omit [NormedSpace ℝ D] in
theorem localized_amplitude_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) n i :
    support ((a.localized i).amplitude n) ⊆ K.carrier n i := by
  intro x hx
  apply hs n i
  intro hz
  exact hx (by simp [localized, hz])

omit [NormedSpace ℝ D] in
theorem localized_pressure_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) n i :
    support ((a.localized i).pressure n) ⊆ K.carrier n i := by
  intro x hx
  apply hs n i
  intro hz
  exact hx (by simp [localized, hz])

omit [NormedSpace ℝ D] in
theorem localized_zero_germs {n} {i} {x}
    (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 0) :
    (a.localized i).amplitude n =ᶠ[𝓝 x] (fun _ => 0) ∧
      (a.localized i).pressure n =ᶠ[𝓝 x] (fun _ => 0) := by
  constructor <;> filter_upwards [hψ] with y hy <;> simp [localized, raw, hy]

theorem localized_correction_zero_germ s d
    {n} {i} {x} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 0) :
    (a.localized i).curlCorrection s d n =ᶠ[𝓝 x] fun _ => 0 := by
  have h := curlCorrection_germ (a.localized_zero_germs hψ).1
    (a.background.frequency n) (a.background.radius n) (a.background.phase n)
    (d.radialField n) (fun _ => d.angular) (d.axialField s n)
  simp [coefficient_zero, curlRemainder_zero] at h
  exact h

theorem corrected_zero_germ s d
    {n} {i} {x} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 0) :
    (a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ => 0 := by
  have h := realizedCoefficient_germ (a.localized_zero_germs hψ).1
    (a.background.frequency n) (a.background.radius n) (d.radialField n)
    (fun _ => d.angular) (d.axialField s n) (a.background.phase n)
  simp [realizedCoefficient_zero] at h
  exact h

theorem localTail_zero_germ d
    {n} {i} {x} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 0) :
    a.localTail d n i =ᶠ[𝓝 x] fun _ => 0 := by
  have hD := along_germ hψ (d.fastField n)
  filter_upwards [hD] with y hy
  change along (d.fastField n) (a.cutoff n i) y • _ = 0
  rw [hy]
  simp [along]

theorem localGood_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d n i :
    support (a.localGood s d n i) ⊆ K.carrier n i := by
  intro x hx
  by_contra hn
  exact hx ((fun {n : ℕ} {i : I} {x : D} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 0) ↦ show a.localGood s d n i =ᶠ[𝓝 x] fun _ => 0 by
      have hp := principal_germ (a.localized_correction_zero_germ s d hψ) (EventuallyEq.refl (𝓝 x) (fun _ => (0 : ℂ)))
        (s.epsilon n) (a.background.frequency n) (a.background.radius n)
        (a.background.frequencyBase n) (a.background.axialBase n) (a.background.phase n)
        (d.radialField n) (fun _ => d.angular) (d.axialField s n) (d.fastField n)
      have hr := remainder_germ (a.corrected_zero_germ s d hψ) (a.localized_zero_germs hψ).2
        (s.epsilon n) (a.background.frequency n) (a.background.radius n)
        (a.background.radialBase n) (a.background.frequencyBase n) (a.background.axialBase n)
        (a.background.phase n) (d.radialField n) (fun _ => d.angular) (d.axialField s n)
        (d.fastField n) (fun _ => d.slow)
      simp [principal_zero] at hp
      simp [remainder_zero] at hr
      filter_upwards [hp, hr] with y hpy hry
      change (a.raw i).principalVelocity s d ((a.localized i).curlCorrection s d) n y +
        (a.corrected s d i).remainder s d n y = 0
      change (a.raw i).principalVelocity s d ((a.localized i).curlCorrection s d) n y = 0 at hpy
      change (a.corrected s d i).remainder s d n y = 0 at hry
      rw [hpy, hry, add_zero]) (zero_germ_of_support (K.closed n i) (hs n i) hn)).self_of_nhds

theorem localTail_support (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    d n i :
    support (a.localTail d n i) ⊆ K.carrier n i := by
  intro x hx
  by_contra hn
  exact hx (a.localTail_zero_germ d (zero_germ_of_support (K.closed n i) (hs n i) hn)).self_of_nhds

omit [NormedSpace ℝ D] in
theorem common_zero_germs (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    {n} {x} (hx : ∀ i, x ∉ K.carrier n i) :
    a.common.amplitude n =ᶠ[𝓝 x] (fun _ => 0) ∧
      a.common.pressure n =ᶠ[𝓝 x] (fun _ => 0) :=
  ⟨copySum_zero_germ K n _ (a.localized_amplitude_support K hs n) hx,
    copySum_zero_germ K n _ (a.localized_pressure_support K hs n) hx⟩

theorem commonCorrected_zero_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d {n} {x}
    (hx : ∀ i, x ∉ K.carrier n i) :
    (a.commonCorrected s d).amplitude n =ᶠ[𝓝 x] fun _ => 0 := by
  have h := realizedCoefficient_germ (a.common_zero_germs K hs hx).1
    (a.background.frequency n) (a.background.radius n) (d.radialField n)
    (fun _ => d.angular) (d.axialField s n) (a.background.phase n)
  simp [realizedCoefficient_zero] at h
  exact h

/-- The global Gaussian field has the full native error as its germ, with
both terms and all cutoff derivatives unchanged. -/
theorem globalGaussian_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    d n {i} {x} (hx : x ∈ K.carrier n i) :
    a.globalGaussian d n =ᶠ[𝓝 x] a.localGaussian d n i := by
  filter_upwards [(copySum_germ K n _ (a.localTail_support K hs d n) hx), (copySum_germ K n (a.cutoff n) (hs n) hx)] with y hTy hψy
  change copySum (a.localTail d n) y + (1 - copySum (a.cutoff n) y) • a.source n y =
    a.localTail d n i y + (1 - a.cutoff n i y) • a.source n y
  rw [hTy, hψy]

/-- The exact uncovered-source term persists outside the cutoff cells. -/
theorem globalGaussian_uncovered_germ (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    d {n} {x} (hx : ∀ i, x ∉ K.carrier n i) :
    a.globalGaussian d n =ᶠ[𝓝 x] a.source n := by
  filter_upwards [(copySum_zero_germ K n _ (a.localTail_support K hs d n) hx), (copySum_zero_germ K n (a.cutoff n) (hs n) hx)] with y hTy hψy
  change copySum (a.localTail d n) y + (1 - copySum (a.cutoff n) y) • a.source n y = _
  rw [hTy, hψy]
  simp [sub_zero, one_smul, zero_add]

/-- Local native cancellation implies cancellation everywhere on the
whole lift.  The source need not vanish on the uncovered complement. -/
theorem common_cancellation (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d
    (hlocal : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      (a.corrected s d i).harmonicResidual s d n x +
          (a.source n x · * carrier (a.background.frequency n) (a.background.phase n) x) =
        (fun j => (a.localGood s d n i x j + a.localGaussian d n i x j) *
          carrier (a.background.frequency n) (a.background.phase n) x))
    n {x} (hx : x ∈ s.domain) :
    (a.commonCorrected s d).harmonicResidual s d n x +
        (a.source n x · * carrier (a.background.frequency n) (a.background.phase n) x) =
      (fun j => (a.globalGood s d n x j + a.globalGaussian d n x j) *
        carrier (a.background.frequency n) (a.background.phase n) x) := by
  by_cases h : ∃ i, x ∈ K.carrier n i
  have commonCorrected_residual_germ 
   {i : I} {x : D}
   (hx : x ∈ K.carrier n i) :
   (a.commonCorrected s d).harmonicResidual s d n =ᶠ[𝓝 x]
   (a.corrected s d i).harmonicResidual s d n := linearResidual_germ
      (vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hx)
        (a.background.frequency n) (a.background.phase n))
      (mode_germ (a.common_pressure_germ K hs n hx)
        (a.background.frequency n) (a.background.phase n))
      (s.epsilon n) (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n)
      (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ => d.slow))
      (LinearWaveResidual.complexBase (a.background.radius n) (a.background.radialBase n)
        (a.background.frequencyBase n) (a.background.axialBase n))
  have globalGood_germ 
   {i : I} {x : D}
   (hx : x ∈ K.carrier n i) : a.globalGood s d n =ᶠ[𝓝 x] a.localGood s d n i := copySum_germ K n _ (a.localGood_support K hs s d n) hx
  · obtain ⟨i, hi⟩ := h
    rw [(commonCorrected_residual_germ hi).self_of_nhds,
      (globalGood_germ hi).self_of_nhds,
      (a.globalGaussian_germ K hs d n hi).self_of_nhds]
    exact hlocal n i x hx hi
  have globalGood_zero_germ 
   {n : ℕ} {x : D}
   (hx : ∀ i, x ∉ K.carrier n i) : a.globalGood s d n =ᶠ[𝓝 x] fun _ => 0 := copySum_zero_germ K n _ (a.localGood_support K hs s d n) hx
  · have hn := not_exists.1 h
    rw [((fun {n : ℕ} {x : D}
   (hx : ∀ i, x ∉ K.carrier n i) ↦ show (a.commonCorrected s d).harmonicResidual s d n =ᶠ[𝓝 x] fun _ => 0 by
        have h := linearResidual_germ (show vectorMode (a.background.frequency n) (a.background.phase n)
            ((a.commonCorrected s d).amplitude n) =ᶠ[𝓝 x] (fun _ => 0) by
            filter_upwards [a.commonCorrected_zero_germ K hs s d hx] with y hy
            ext i
            simp [vectorMode, mode, hy, Pi.zero_apply, zero_mul]) (show mode (a.background.frequency n) (a.background.phase n)
            (a.common.pressure n) =ᶠ[𝓝 x] (fun _ => 0) by
            filter_upwards [(a.common_zero_germs K hs hx).2] with y hy
            simp [mode, hy, zero_mul]) (s.epsilon n) (a.background.radius n)
          (d.radialField n) (fun _ => d.angular) (d.axialField s n)
          (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ => d.slow))
          (LinearWaveResidual.complexBase (a.background.radius n) (a.background.radialBase n)
            (a.background.frequencyBase n) (a.background.axialBase n))
        simp [linearResidual_zero] at h
        exact h) hn).self_of_nhds,
      (globalGood_zero_germ hn).self_of_nhds,
      (a.globalGaussian_uncovered_germ K hs d hn).self_of_nhds]
    simp [zero_add, Pi.zero_apply]

theorem localGaussian_zero_of_cutoff_one d
    {n} {i} {x} (hψ : a.cutoff n i =ᶠ[𝓝 x] fun _ => 1) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hψ, (along_germ hψ (d.fastField n))] with y hψy hDy
  change along (d.fastField n) (a.cutoff n i) y • _ + (1 - a.cutoff n i y) • _ = 0
  rw [hDy, hψy]
  simp [along]

theorem localGaussian_zero_of_fields d
    {n} {i} {x}
    (hu : a.amplitude n i =ᶠ[𝓝 x] fun _ => 0) (hf : a.source n =ᶠ[𝓝 x] fun _ => 0) :
    a.localGaussian d n i =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hu, hf] with y huy hfy
  simp [localGaussian, excludedSlotError, huy, hfy, smul_zero, add_zero]

/-- The globally assembled velocity is the actual curl of the globally
assembled potential whenever the native construction has that identity. -/
theorem common_realizes_curl (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d
    (hnative : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ => d.angular)
        (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n) x)
    n {x} (hx : x ∈ s.domain) :
    cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) (a.common.curlPotential s d n) x =
    vectorMode (a.background.frequency n) (a.background.phase n)
      ((a.commonCorrected s d).amplitude n) x := by
  by_cases h : ∃ i, x ∈ K.carrier n i
  have common_potential_germ 
   {i : I} {x : D}
   (hx : x ∈ K.carrier n i) :
   a.common.curlPotential s d n =ᶠ[𝓝 x] (a.localized i).curlPotential s d n := potential_germ (a.common_amplitude_germ K hs n hx) (a.background.frequency n)
      (a.background.radius n) (a.background.phase n) (d.radialField n)
      (fun _ => d.angular) (d.axialField s n)
  · obtain ⟨i, hi⟩ := h
    rw [(curl_germ (common_potential_germ hi) (a.background.radius n)
      (d.radialField n) (fun _ => d.angular) (d.axialField s n)).self_of_nhds]
    rw [(vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hi)
      (a.background.frequency n) (a.background.phase n)).self_of_nhds]
    exact hnative n i x hx hi
  · have hn := not_exists.1 h
    rw [(curl_germ ((fun {n : ℕ} {x : D}
   (hx : ∀ i, x ∉ K.carrier n i) ↦ show a.common.curlPotential s d n =ᶠ[𝓝 x] fun _ => 0 by
        have h := potential_germ (a.common_zero_germs K hs hx).1 (a.background.frequency n)
          (a.background.radius n) (a.background.phase n) (d.radialField n)
          (fun _ => d.angular) (d.axialField s n)
        simp [vectorPotential_zero] at h
        exact h) hn) (a.background.radius n)
      (d.radialField n) (fun _ => d.angular) (d.axialField s n)).self_of_nhds]
    rw [(vectorMode_germ (a.commonCorrected_zero_germ K hs s d hn)
      (a.background.frequency n) (a.background.phase n)).self_of_nhds]
    ext i
    simp [cylindricalCurl_zero, vectorMode, mode]

/-- A local differential identity is transported through full neighborhood
germs, so the support boundary contributes no extra divergence. -/
theorem common_divergence_zero (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d
    (hnative : ∀ n i x, x ∈ s.domain → x ∈ K.carrier n i →
      cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ => d.angular)
        (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
          ((a.corrected s d i).amplitude n)) x = 0)
    n {x} (hx : x ∈ s.domain) :
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ => d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.commonCorrected s d).amplitude n)) x = 0 := by
  by_cases h : ∃ i, x ∈ K.carrier n i
  · obtain ⟨i, hi⟩ := h
    exact (divergence_germ (vectorMode_germ (a.commonCorrected_amplitude_germ K hs s d n hi)
        (a.background.frequency n) (a.background.phase n)) (a.background.radius n)
        (d.radialField n) (fun _ => d.angular) (d.axialField s n)).self_of_nhds.trans (hnative n i x hx hi)
  · have hu : vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.commonCorrected s d).amplitude n) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [a.commonCorrected_zero_germ K hs s d (not_exists.1 h)] with y hy
      ext i
      simp [vectorMode, mode, hy, Pi.zero_apply, zero_mul]
    simpa [cylindricalDivergence_zero] using (divergence_germ hu (a.background.radius n) (d.radialField n)
        (fun _ => d.angular) (d.axialField s n)).self_of_nhds

open CopyAngularInvariance in
theorem common_amplitude_invariant v
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i)) n :
    Invariant v (a.common.amplitude n) :=
  Invariant.tsum_invariant (fun i => (hψ n i).map₂ (hu n i) (fun r u => r • u))

open CopyAngularInvariance in
theorem common_pressure_invariant v
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hp : ∀ n i, Invariant v (a.pressure n i)) n :
    Invariant v (a.common.pressure n) :=
  Invariant.tsum_invariant (fun i => (hψ n i).map₂ (hp n i) (fun r p => (r : ℂ) * p))

open CopyAngularInvariance in
theorem commonCorrected_invariant s d v
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i))
    (hR : ∀ n, Invariant v (a.background.radius n))
    (hr : ∀ n, Invariant v (d.radialField n))
    (hz : ∀ n, Invariant v (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase v m (a.background.phase n)) n :
    Invariant v ((a.commonCorrected s d).amplitude n) := by
  obtain ⟨m, hm⟩ := hΦ n
  exact realizedCoefficient_invariant (hR n) (hr n) (Invariant.const _) (hz n) hm
    (a.common_amplitude_invariant v hψ hu n) (a.background.frequency n)

open CopyAngularInvariance in
theorem globalGaussian_invariant d v
    (hψ : ∀ n i, Invariant v (a.cutoff n i))
    (hu : ∀ n i, Invariant v (a.amplitude n i))
    (hf : ∀ n, Invariant v (a.source n)) n :
    Invariant v (a.globalGaussian d n) := (Invariant.tsum_invariant (fun i =>
      ((hψ n i).along (Invariant.const _)).map₂ (hu n i) (fun r u => r • u)) : Invariant v (a.globalTail d n)).map₂ ((Invariant.tsum_invariant (hψ n) : Invariant v (a.cutoffSum n)).map₂ (hf n) (fun r f => (1 - r) • f)) (fun u w => u + w)

open CopyAngularInvariance in
theorem globalGood_invariant s d
    (hψ : ∀ n i, Invariant d.angular (a.cutoff n i))
    (hu : ∀ n i, Invariant d.angular (a.amplitude n i))
    (hp : ∀ n i, Invariant d.angular (a.pressure n i))
    (hR : ∀ n, Invariant d.angular (a.background.radius n))
    (hb : ∀ n, Invariant d.angular (a.background.radialBase n))
    (hF : ∀ n, Invariant d.angular (a.background.frequencyBase n))
    (hG : ∀ n, Invariant d.angular (a.background.axialBase n))
    (hr : ∀ n, Invariant d.angular (d.radialField n))
    (hz : ∀ n, Invariant d.angular (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase d.angular m (a.background.phase n)) n :
    Invariant d.angular (a.globalGood s d n) :=
  Invariant.tsum_invariant (fun i => constructedGood_invariant (a := a.raw i)
    (a.cutoff · i) hR hb hF hG hr hz hΦ (hu · i) (hp · i)
    (hψ · i) n)

end CopyData

end WaveData

section ActualParticularData

open CommonCoverSolve TorusInverse TorusAverages ParticularWaveBounds
open ParticularWaveAssembly HarmonicCalculus LinearWaveBounds
open CorrectionState ErrorHarmonics

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual complex copy solves with arbitrary band-dependent entry/exit
times.  In particular, a transported clock may use `exit = length / clock`.
The tangent coefficients, source, geometry, and frequency are the actual
inputs of `complexCopyVelocity` and its projected pressure. -/
noncomputable def complexCopyData (base : WaveCoefficients (P × Plane))
    (t : ℕ → TangentData P ProblemStatement.Space) (source : ℕ → P × Plane → ComplexVector)
    (g : ℕ → Geometry) (entry exit : ℕ → ℝ) (hab : ∀ n, entry n ≤ exit n)
    (κ : ℕ → Plane → ℝ) : CopyData (P × Plane) Frequency where
  background := base
  amplitude n k := complexCopyVelocity (t n) (source n) (g n) (hab n) k
  pressure n k := complexCopyPressure (t n) (source n) (g n) (hab n) k (base.frequency n)
  cutoff n k z := κ n ((g n).coordinates k z.2)
  source := source

end ActualParticularData

end NavierStokes.PeriodizedWaveBounds
