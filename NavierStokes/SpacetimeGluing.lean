module

public import NavierStokes.SpacetimeEndpoint
public import NavierStokes.SpatialBorelExtension
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open ContinuousLinearMap

@[expose] public section

/-!
# Joint smooth gluing from matching normal time jets

Normal derivatives below are actual directional derivatives of joint fields.
The final interface uses the actual one-sided `iteratedDerivWithin` of time
slices. Equality of full mixed derivative tensors is not an input assumption.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SpacetimeGluing
open scoped Topology ContDiff

abbrev Space := ProblemStatement.Space
abbrev SpaceTime := ProblemStatement.SpaceTime

noncomputable def timeVector : SpaceTime := (1, 0)

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by aesop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def directional (s : Set SpaceTime) (f : SpaceTime → V) (v : SpaceTime)
    (z : SpaceTime) : V := fderivWithin ℝ f s z v

noncomputable def normalIter (s : Set SpaceTime) (f : SpaceTime → V) : ℕ → SpaceTime → V
  | 0 => f
  | n + 1 => directional s (normalIter s f n) timeVector

theorem directional_contDiffOn {s} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s) v :
    ContDiffOn ℝ ∞ (directional s f v) s :=
  (hf.fderivWithin hs infty_add_one_le).clm_apply contDiffOn_const

theorem normalIter_contDiffOn {s} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s) n :
    ContDiffOn ℝ ∞ (normalIter s f n) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact directional_contDiffOn ih hs timeVector

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Schwarz's theorem commutes two fixed directional derivatives on a
regular closed domain; no symmetry of full higher tensors is assumed. -/
theorem directional_commute {s} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (hregular : s ⊆ closure (interior s)) {z} (hz : z ∈ s)
    v w :
    directional s (directional s f v) w z =
      directional s (directional s f w) v z := by
  have hd := ((hf.fderivWithin hs infty_add_one_le).differentiableOn (by simp)) z hz
  unfold directional
  rw [(fderivWithin_clm_apply (c := fderivWithin ℝ f s) (u := fun _ => v)
      (hs z hz) hd (differentiableWithinAt_const v)), (fderivWithin_clm_apply (c := fderivWithin ℝ f s) (u := fun _ => w)
      (hs z hz) hd (differentiableWithinAt_const w))]
  simp [fderivWithin_const_apply, comp_zero, zero_add]
  exact ((hf z hz).isSymmSndFDerivWithinAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
    hs (hregular hz) hz).eq w v

/-- Any fixed directional derivative commutes with every normal iterate. -/
theorem normalIter_directional {s} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (hregular : s ⊆ closure (interior s)) v n :
    EqOn (normalIter s (directional s f v) n)
      (directional s (normalIter s f n) v) s := by
  induction n with
  | zero => intro z hz; rfl
  | succ n ih =>
    intro z hz
    change directional s (normalIter s (directional s f v) n) timeVector z =
      directional s (directional s (normalIter s f n) timeVector) v z
    change fderivWithin ℝ (normalIter s (directional s f v) n) s z timeVector = _
    rw [(fderivWithin_congr' (𝕜 := ℝ) ih hz)]
    exact directional_commute (normalIter_contDiffOn hf hs n) hs hregular hz v timeVector

/-- The joint normal iterates equal the genuine one-dimensional derivatives
of the time slice, including at a one-sided boundary. -/
theorem time_slice_iteratedDerivWithin {I} {f : SpaceTime → V}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ))
    (x : Space) n :
    EqOn (iteratedDerivWithin n (fun t => f (t, x)) I)
      (fun t => normalIter (I ×ˢ univ) f n (t, x)) I := by
  induction n with
  | zero => simp [iteratedDerivWithin_zero, normalIter, eqOn_refl]
  | succ n ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
    exact (show HasDerivWithinAt (fun y => normalIter (I ×ˢ univ) f n (y, x))
        (normalIter (I ×ˢ univ) f (n + 1) (t, x)) I t by
        simpa [Function.comp_def, comp_apply,
          inl_apply, normalIter, directional, timeVector] using
          (((normalIter_contDiffOn hf (hI.prod uniqueDiffOn_univ) n).differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp t
              (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
              (fun y hy => show (y, x) ∈ I ×ˢ univ from ⟨hy, mem_univ x⟩)).hasDerivWithinAt).derivWithin (hI t ht)

/-- Matching boundary values gives matching tangential derivatives; together
with the first normal derivative this determines the full Frechet derivative. -/
theorem boundary_fderiv_eq {s t} {f g : SpaceTime → V} {T}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (hBs : ∀ x : Space, (T, x) ∈ s) (hBt : ∀ x : Space, (T, x) ∈ t)
    (hvalue : ∀ x : Space, f (T, x) = g (T, x))
    (hnormal : ∀ x : Space, directional s f timeVector (T, x) =
      directional t g timeVector (T, x)) (x : Space) :
    fderivWithin ℝ f s (T, x) = fderivWithin ℝ g t (T, x) := by
  apply ContinuousLinearMap.ext
  intro v
  have hA := congrArg (fun A => A v.2) ((show HasFDerivAt (fun y => f (T, y))
      ((fderivWithin ℝ f s (T, x)).comp (inr ℝ ℝ Space)) x by
      simpa [Function.comp_def, hasFDerivWithinAt_univ] using (((hf.differentiableOn (by simp) (T, x) (hBs x)).hasFDerivWithinAt).comp x (s := univ) (hasFDerivAt_prodMk_right T x).hasFDerivWithinAt
          (fun y _ => hBs y))).unique ((show HasFDerivAt (fun y => g (T, y))
      ((fderivWithin ℝ g t (T, x)).comp (inr ℝ ℝ Space)) x by
      simpa [Function.comp_def, hasFDerivWithinAt_univ] using (((hg.differentiableOn (by simp) (T, x) (hBt x)).hasFDerivWithinAt).comp x (s := univ) (hasFDerivAt_prodMk_right T x).hasFDerivWithinAt
          (fun y _ => hBt y))).congr_of_eventuallyEq (Eventually.of_forall hvalue)))
  simp [comp_apply, inr_apply] at hA
  have hB : fderivWithin ℝ f s (T, x) timeVector =
      fderivWithin ℝ g t (T, x) timeVector := hnormal x
  rw [(show v = v.1 • timeVector + (0, v.2) by ext <;> simp [timeVector]), map_add, map_add, map_smul, map_smul, hB, hA]

/-- Matching normal trace functions implies matching normal traces after
any directional derivative. The proof derives, rather than assumes, the
necessary tangential and mixed derivative equalities. -/
theorem normal_match_directional {s t} {f g : SpaceTime → V} {T}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hregularS : s ⊆ closure (interior s)) (hregularT : t ⊆ closure (interior t))
    (hBs : ∀ x : Space, (T, x) ∈ s) (hBt : ∀ x : Space, (T, x) ∈ t)
    (hmatch : ∀ n, ∀ x : Space, normalIter s f n (T, x) = normalIter t g n (T, x))
    v n (x : Space) :
    normalIter s (directional s f v) n (T, x) =
      normalIter t (directional t g v) n (T, x) := by
  rw [normalIter_directional hf hs hregularS v n (hBs x),
    normalIter_directional hg ht hregularT v n (hBt x)]
  exact congrArg (fun A => A v) (boundary_fderiv_eq (normalIter_contDiffOn hf hs n)
      (normalIter_contDiffOn hg ht n) hBs hBt (hmatch n) (hmatch (n + 1)) x)

abbrev past (T : ℝ) : Set SpaceTime := SpacetimeEndpoint.closedPast T
def future (T : ℝ) : Set SpaceTime := Ici T ×ˢ univ

theorem past_uniqueDiff T : UniqueDiffOn ℝ (past T) :=
  SpacetimeEndpoint.closedPast_uniqueDiff T

theorem future_uniqueDiff T : UniqueDiffOn ℝ (future T) :=
  (uniqueDiffOn_Ici T).prod uniqueDiffOn_univ

theorem past_regular T : past T ⊆ closure (interior (past T)) := by simp [past, SpacetimeEndpoint.closedPast, interior_prod_eq, interior_Iic, interior_univ, closure_prod_eq, closure_Iio, closure_univ]

theorem future_regular T : future T ⊆ closure (interior (future T)) := by simp [future, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq, closure_Ioi, closure_univ]

theorem past_union_future T : past T ∪ future T = univ := by
  ext z
  simp [past, SpacetimeEndpoint.closedPast, future, mem_union, mem_prod,
    mem_Iic, mem_Ici, mem_univ, and_true, iff_true]
  exact le_total z.1 T

/-- Glue along the time hyperplane, using the past branch at the join. -/
def glue {W : Type*} (T : ℝ) (f g : SpaceTime → W) (z : SpaceTime) : W :=
  if z.1 ≤ T then f z else g z

theorem glue_eqOn_past {W} T (f g : SpaceTime → W) :
    EqOn (glue T f g) f (past T) := by
  intro z hz
  exact ite_eq_left hz.1

theorem glue_eqOn_future {W} {T} {f g : SpaceTime → W}
    (hvalue : ∀ x : Space, f (T, x) = g (T, x)) :
    EqOn (glue T f g) g (future T) := by
  rintro ⟨t, x⟩ ht
  by_cases h : t ≤ T
  · have heq : t = T := le_antisymm h ht.1
    subst t
    exact (ite_eq_left le_rfl).trans (hvalue x)
  · exact ite_eq_right h

/-- Actual full Frechet derivatives glue when their boundary values match. -/
theorem hasFDerivAt_glue {T} {f g}
    {df dg : SpaceTime → SpaceTime →L[ℝ] V}
    (hf : ∀ z ∈ past T, HasFDerivWithinAt f (df z) (past T) z)
    (hg : ∀ z ∈ future T, HasFDerivWithinAt g (dg z) (future T) z)
    (hvalue : ∀ x : Space, f (T, x) = g (T, x))
    (hderiv : ∀ x : Space, df (T, x) = dg (T, x)) z :
    HasFDerivAt (glue T f g) (glue T df dg z) z := by
  have hL (y : SpaceTime) (hy : y ∈ past T) :
      HasFDerivWithinAt (glue T f g) (df y) (past T) y :=
    (hf y hy).congr' (glue_eqOn_past T f g) hy
  have hR (y : SpaceTime) (hy : y ∈ future T) :
      HasFDerivWithinAt (glue T f g) (dg y) (future T) y :=
    (hg y hy).congr' (glue_eqOn_future hvalue) hy
  rcases z with ⟨t, x⟩
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hA : past T ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Iic_mem_nhds hlt) univ_mem
    simpa [glue, ite_eq_left hlt.le] using
      (hL (t, x) ⟨hlt.le, mem_univ x⟩).hasFDerivAt hA
  · subst t
    simpa [past_union_future, hasFDerivWithinAt_univ, glue, ite_eq_left le_rfl] using ((hL (T, x) ⟨mem_Iic.2 (le_refl T), mem_univ x⟩).union (show HasFDerivWithinAt (glue T f g) (df (T, x))
        (future T) (T, x) by
        rw [hderiv x]
        exact hR (T, x) ⟨mem_Ici.2 (le_refl T), mem_univ x⟩))
  · have hA : future T ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Ici_mem_nhds hgt) univ_mem
    simpa [glue, ite_eq_right (not_le_of_gt hgt)] using
      (hR (t, x) ⟨hgt.le, mem_univ x⟩).hasFDerivAt hA

/-- First-order joint gluing needs only value and first normal-derivative
matching; spatial derivative matching is a consequence. -/
theorem hasFDerivAt_glue_of_normal {T} {f g : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hvalue : ∀ x : Space, f (T, x) = g (T, x))
    (hnormal : ∀ x : Space, directional (past T) f timeVector (T, x) =
      directional (future T) g timeVector (T, x)) z :
    HasFDerivAt (glue T f g)
      (glue T (fderivWithin ℝ f (past T)) (fderivWithin ℝ g (future T)) z) z := by
  apply hasFDerivAt_glue
  · intro y hy
    exact (hf.differentiableOn (by simp) y hy).hasFDerivWithinAt
  · intro y hy
    exact (hg.differentiableOn (by simp) y hy).hasFDerivWithinAt
  · exact hvalue
  · exact boundary_fderiv_eq hf hg (⟨mem_Iic.2 (le_refl T), mem_univ ·⟩)
      (⟨mem_Ici.2 (le_refl T), mem_univ ·⟩) hvalue hnormal

/-- Finite-order induction from all matching normal jets. The induction
keeps the codomain fixed and differentiates in each spacetime direction. -/
theorem contDiff_glue_finite {T} {f g : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hmatch : ∀ n, ∀ x : Space,
      normalIter (past T) f n (T, x) = normalIter (future T) g n (T, x))
    (m : ℕ) : ContDiff ℝ m (glue T f g) := by
  induction m generalizing f g with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 (fun z =>
      (hasFDerivAt_glue_of_normal hf hg (hmatch 0) (hmatch 1) z).continuousAt))
  | succ m ih =>
    have hD := hasFDerivAt_glue_of_normal hf hg (hmatch 0) (hmatch 1)
    simpa [Nat.cast_add, Nat.cast_one] using (show ContDiff ℝ ((m : WithTop ℕ∞) + 1) (glue T f g) by
        apply contDiff_succ_iff_fderiv_apply.2
        refine ⟨fun z => (hD z).differentiableAt, by simp, ?_⟩
        intro v
        rw [(show (fderiv ℝ (glue T f g) · v) =
            glue T (directional (past T) f v) (directional (future T) g v) by
            funext z
            rw [(hD z).fderiv]
            by_cases hz : z.1 ≤ T <;> simp [glue, directional, hz, ite_true, ite_false])]
        apply ih (directional_contDiffOn hf (past_uniqueDiff T) v)
          (directional_contDiffOn hg (future_uniqueDiff T) v)
        exact normal_match_directional hf hg (past_uniqueDiff T) (future_uniqueDiff T)
          (past_regular T) (future_regular T)
          (⟨mem_Iic.2 (le_refl T), mem_univ ·⟩)
          (⟨mem_Ici.2 (le_refl T), mem_univ ·⟩) hmatch v)

/-- Joint `C∞` gluing, expressed in actual one-sided time-slice jets.
No matching of mixed Frechet tensors is assumed: it is derived from the
normal trace functions and Schwarz's theorem. -/
theorem contDiff_glue {T} {f g : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hmatch : ∀ n, ∀ x : Space,
      iteratedDerivWithin n (fun t => f (t, x)) (Iic T) T =
        iteratedDerivWithin n (fun t => g (t, x)) (Ici T) T) :
    ContDiff ℝ ∞ (glue T f g) := by
  apply contDiff_infty.2
  apply contDiff_glue_finite hf hg
  intro n x
  exact (time_slice_iteratedDerivWithin (uniqueDiffOn_Iic T) hf x n
    (mem_Iic.2 (le_refl T))).symm.trans ((hmatch n x).trans
      (time_slice_iteratedDerivWithin (uniqueDiffOn_Ici T) hg x n
        (mem_Ici.2 (le_refl T))))

/-- The actual normal jet of a closed-past field, viewed as a spatial
coefficient for the Taylor--Borel construction. -/
def normalTrace (T : ℝ) (f : SpaceTime → V) (n : ℕ) (x : Space) : V :=
  normalIter (past T) f n (T, x)

theorem normalTrace_contDiff {T} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) n :
    ContDiff ℝ ∞ (normalTrace T f n) := (normalIter_contDiffOn hf (past_uniqueDiff T) n).comp_contDiff
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : Space => (T, x)))
    (fun x => show (T, x) ∈ past T from ⟨le_refl T, mem_univ x⟩)

theorem normalTrace_eq_time_jet {T} {f : SpaceTime → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) n x :
    normalTrace T f n x = iteratedDerivWithin n (fun t => f (t, x)) (Iic T) T := (time_slice_iteratedDerivWithin (uniqueDiffOn_Iic T) hf x n
    (mem_Iic.2 (le_refl T))).symm

section Complete

variable [CompleteSpace V]

/-- A constructed global extension: join the closed-past field to the
Taylor--Borel realization of its actual normal jets. -/
def smoothExtension (T : ℝ) (f : SpaceTime → V) (hf : ContDiffOn ℝ ∞ f (past T)) :
    SpaceTime → V :=
  glue T f (SpatialBorelExtension.rightExtension (normalTrace T f)
    (normalTrace_contDiff hf) T)

theorem smoothExtension_contDiff {T} {f : SpaceTime → V}
    hf : ContDiff ℝ ∞ (smoothExtension T f hf) := by
  apply contDiff_glue hf
    (SpatialBorelExtension.rightExtension_contDiff (normalTrace T f)
      (normalTrace_contDiff hf) T).contDiffOn
  intro n x
  rw [SpatialBorelExtension.rightExtension_right_jets]
  exact (normalTrace_eq_time_jet hf n x).symm

omit [CompleteSpace V] in
theorem smoothExtension_eqOn_past {T} {f : SpaceTime → V}
    hf : EqOn (smoothExtension T f hf) f (past T) :=
  glue_eqOn_past T f _

omit [CompleteSpace V] in
theorem smoothExtension_zero_from {T} {f : SpaceTime → V}
    hf {t} (ht : T + 1 ≤ t) (x : Space) :
    smoothExtension T f hf (t, x) = 0 := by
  simp [smoothExtension, glue, ite_eq_right (show ¬t ≤ T by linarith)]
  exact SpatialBorelExtension.rightExtension_zero_from (normalTrace T f)
    (normalTrace_contDiff hf) T ht x

/-- Every full mixed jet on the past, including the boundary, is preserved. -/
theorem smoothExtension_iteratedFDeriv {T} {f : SpaceTime → V}
    hf n {z} (hz : z ∈ past T) :
    iteratedFDeriv ℝ n (smoothExtension T f hf) z = iteratedFDerivWithin ℝ n f (past T) z := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (past_uniqueDiff T)
    ((smoothExtension_contDiff hf).of_le (nat_le_infty n)).contDiffAt hz]
  exact iteratedFDerivWithin_congr (smoothExtension_eqOn_past hf) hz n

omit [CompleteSpace V] in
theorem smoothExtension_unit_periods {T} {f : SpaceTime → V}
    hf
    (hperiod : ProblemStatement.UnitSpatialPeriodsOn (Iic T) f) :
    ProblemStatement.UnitSpatialPeriodsOn univ (smoothExtension T f hf) := by
  intro t _ x i
  exact (fun {T : ℝ} {f : SpaceTime → V}
      hf p
      (hperiod : ∀ t ≤ T, ∀ x : Space, f (t, x + p) = f (t, x)) t x ↦ show smoothExtension T f hf (t, x + p) = smoothExtension T f hf (t, x) by
      by_cases ht : t ≤ T
      · simp_all [smoothExtension, glue, ite_eq_left ht, ite_eq_left]
      · simp [smoothExtension, glue, ite_eq_right ht]
        exact SpatialBorelExtension.rightExtension_add_period (normalTrace T f)
          (normalTrace_contDiff hf) T p ((fun {T : ℝ} {f : SpaceTime → V}
          (hf : ContDiffOn ℝ ∞ f (past T)) p
          (hperiod : ∀ t ≤ T, ∀ x : Space, f (t, x + p) = f (t, x)) n x ↦ show normalTrace T f n (x + p) = normalTrace T f n x by
              rw [normalTrace_eq_time_jet hf, normalTrace_eq_time_jet hf]
              exact iteratedDerivWithin_congr (fun t ht => hperiod t ht x) (mem_Iic.2 (le_refl T))) hf p hperiod) t x) hf (ProblemStatement.coordinateVector i)
    (fun s hs y => hperiod s hs y i) t x

end Complete

end NavierStokes.SpacetimeGluing
