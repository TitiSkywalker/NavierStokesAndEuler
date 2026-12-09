module

public import NavierStokes.ChartScales
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.LemmasAux
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Support
open Real

@[expose] public section

/-!
# Concrete squared partitions on the line and on slow-coordinate grids

Integer translates of one compactly supported smooth bump are normalized by
the square root of their locally finite sum of squares. Every object below is
constructed; no partition-of-unity or derivative-bound hypothesis is assumed.
-/

noncomputable section

namespace NavierStokes.SquaredPartition

open Set Filter Function
open scoped Topology ContDiff BigOperators

/-- A smooth locally finite sum is smooth. This elementary version uses finite
sums on neighborhoods, so no uniform convergence premise is needed. -/
theorem contDiff_finsum_of_locallyFinite {ι E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfin : LocallyFinite fun i => support (f i)) :
    ContDiff ℝ ∞ (∑ᶠ i, f i ·) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  obtain ⟨U, hU, hfinite⟩ := hfin x
  exact (ContDiff.contDiffAt (ContDiff.sum fun i _ => hf i)).congr_of_eventuallyEq (show (∑ᶠ i, f i ·) =ᶠ[𝓝 x]
      (∑ i ∈ hfinite.toFinset, f i ·) by
      filter_upwards [hU] with y hy
      apply finsum_eq_sum_of_support_subset
      intro i hi
      exact hfinite.mem_toFinset.2 ⟨y, hi, hy⟩)

/-- One fixed bump: equal to one on `[-1/2,1/2]`, positive on `(-1,1)`. -/
def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def translatedBump (k : ℤ) (x : ℝ) : ℝ := bump (x - k)

theorem translatedBump_smooth k : ContDiff ℝ ∞ (translatedBump k) :=
  bump.contDiff.comp (contDiff_id.sub contDiff_const)

theorem translatedBump_support k :
    support (translatedBump k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  ext x
  change bump (x - k) ≠ 0 ↔ _
  rw [← mem_support, bump.support_eq]
  simp [Metric.mem_ball, dist_eq, sub_zero, bump, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem integer_intervals_locallyFinite :
    LocallyFinite fun k : ℤ => Icc ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  apply (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 3)).subset
  rintro k ⟨y, hy, hyx⟩
  have hB := Int.floor_le x
  have hA := Int.lt_floor_add_one x
  exact ⟨by exact_mod_cast (show ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ k by
      push_cast
      linarith [hy.2, hyx.1]), by exact_mod_cast (show (k : ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) by
      push_cast
      linarith [hy.1, hyx.2])⟩

theorem squaredBump_locallyFinite :
    LocallyFinite fun k => support (translatedBump k · ^ 2) := by
  apply (show LocallyFinite fun k => support (translatedBump k) by
      apply integer_intervals_locallyFinite.subset
      intro k
      rw [translatedBump_support]
      exact Ioo_subset_Icc_self).subset
  intro k x hx
  change translatedBump k x ≠ 0
  intro h
  exact hx (by simp [h])

def denominatorSquared (x : ℝ) : ℝ := ∑ᶠ k, translatedBump k x ^ 2

theorem denominatorSquared_pos x : 0 < denominatorSquared x := by
  apply finsum_pos (fun k => sq_nonneg (translatedBump k x))
  · refine ⟨⌊x⌋, pow_pos ?_ 2⟩
    apply bump.pos_of_mem_ball
    simp only [Metric.mem_ball, dist_eq, sub_zero, bump, abs_lt]
    constructor
    · linarith [Int.floor_le x]
    · linarith [Int.lt_floor_add_one x]
  · exact squaredBump_locallyFinite.point_finite x

theorem denominatorSquared_smooth : ContDiff ℝ ∞ denominatorSquared :=
  contDiff_finsum_of_locallyFinite (fun k => (translatedBump_smooth k).pow 2)
    squaredBump_locallyFinite

def lineMask (k : ℤ) (x : ℝ) : ℝ :=
  translatedBump k x / sqrt (denominatorSquared x)

theorem lineMask_smooth k : ContDiff ℝ ∞ (lineMask k) := (translatedBump_smooth k).div
    (denominatorSquared_smooth.sqrt (fun x => (denominatorSquared_pos x).ne'))
    (fun x => (sqrt_pos.2 (denominatorSquared_pos x)).ne')

theorem lineMask_support k :
    support (lineMask k) = Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) := by
  ext x
  rw [← translatedBump_support]
  change translatedBump k x / sqrt (denominatorSquared x) ≠ 0 ↔
    translatedBump k x ≠ 0
  rw [div_ne_zero_iff]
  exact and_iff_left (sqrt_pos.2 (denominatorSquared_pos x)).ne'

theorem lineMask_tsupport k :
    tsupport (lineMask k) = Icc ((k : ℝ) - 1) ((k : ℝ) + 1) := by grind [tsupport, lineMask_support, closure_Ioo]

theorem lineMask_locallyFinite : LocallyFinite fun k => tsupport (lineMask k) := by simp [lineMask_tsupport, integer_intervals_locallyFinite]

theorem lineMask_sum_sq x : (∑ᶠ k, lineMask k x ^ 2) = 1 := by
  simp [lineMask, div_pow, sq_sqrt (denominatorSquared_pos x).le]
  simp [div_eq_mul_inv]
  rw [← finsum_mul _ _]
  exact mul_inv_cancel₀ (denominatorSquared_pos x).ne'

/-- All masks are translates of a single normalized profile. -/
theorem lineMask_eq_translate k x :
    lineMask k x = lineMask 0 (x - k) := by
  simp [lineMask, translatedBump, Int.cast_zero, sub_zero, (fun (k : ℤ) x ↦ show denominatorSquared (x - k) = denominatorSquared x by
      simpa [Int.cast_neg, sub_eq_add_neg] using (fun (k : ℤ) ↦ show denominatorSquared (x + k) = denominatorSquared x by
          unfold denominatorSquared
          apply finsum_eq_of_bijective (fun j => j - k)
          · constructor
            · intro a b hab
              change a - k = b - k at hab
              omega
            · intro b
              exact ⟨b + k, by change b + k - k = b; omega⟩
          · intro j
            unfold translatedBump
            congr 2
            push_cast
            ring) (-k))]

def gridMask (δ : ℝ) (k : ℤ) (x : ℝ) : ℝ := lineMask k (x / δ)

theorem gridMask_smooth δ k : ContDiff ℝ ∞ (gridMask δ k) :=
  (lineMask_smooth k).comp (contDiff_id.div_const δ)

theorem gridMask_support δ (hδ : 0 < δ) k :
    support (gridMask δ k) = Ioo (δ * k - δ) (δ * k + δ) := by
  ext x
  change x / δ ∈ support (lineMask k) ↔ _
  rw [lineMask_support]
  simp [mem_Ioo]
  rw [lt_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem gridMask_tsupport δ (hδ : 0 < δ) k :
    tsupport (gridMask δ k) = Icc (δ * k - δ) (δ * k + δ) := by grind [tsupport, gridMask_support δ hδ, gridMask_support, closure_Ioo]

theorem gridMask_compactSupport δ (hδ : 0 < δ) k :
    HasCompactSupport (gridMask δ k) := by
  rw [HasCompactSupport, gridMask_tsupport δ hδ]
  exact isCompact_Icc

theorem gridMask_locallyFinite δ :
    LocallyFinite fun k => support (gridMask δ k) := by
  change LocallyFinite fun k => (fun x => x / δ) ⁻¹' support (lineMask k)
  exact (lineMask_locallyFinite.subset fun k => subset_closure : LocallyFinite fun k => support (lineMask k)).preimage_continuous (continuous_id.div_const δ)

def productMask {d : ℕ} (δ : ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, gridMask δ (k j) (x j)

theorem productMask_smooth {d} δ (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (productMask δ k) := by
  apply contDiff_prod
  intro j _
  exact (gridMask_smooth δ (k j)).comp (contDiff_apply ℝ ℝ j)

theorem productMask_support {d} δ (k : Fin d → ℤ) :
    support (productMask δ k) = ⋂ j, (· j) ⁻¹' support (gridMask δ (k j)) := by
  ext x
  simp [mem_support, productMask, Finset.prod_ne_zero_iff]

theorem productMask_tsupport_subset {d} δ (hδ : 0 < δ) (k : Fin d → ℤ) :
    tsupport (productMask δ k) ⊆
      Set.pi univ (fun j => Icc (δ * k j - δ) (δ * k j + δ)) := by
  apply closure_minimal
  · intro x hx j _
    have hxj := mem_iInter.1 ((productMask_support δ k) ▸ hx) j
    change x j ∈ support (gridMask δ (k j)) at hxj
    have hc := subset_closure hxj
    change x j ∈ tsupport (gridMask δ (k j)) at hc
    simpa [gridMask_tsupport δ hδ] using hc
  · exact (isCompact_univ_pi fun _ => isCompact_Icc).isClosed

/-- Compact smooth profiles have a finite bound at every fixed derivative order. -/
theorem exists_uniform_jet_bound {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) m :
    ∃ C, 0 < C ∧ ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C := by
  obtain ⟨B, hB⟩ := (show BddAbove (range fun x => ‖iteratedFDeriv ℝ m f x‖) by
      apply (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
      exact (hc.iteratedFDeriv m).comp_left norm_zero)
  exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x => (hB (mem_range_self x)).trans (le_max_left _ _)⟩

/-- Full Fréchet jets of a translated rescaling cost one inverse scale per
derivative, with no dependence on the translation. -/
theorem rescale_jet_bound {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {m} {C}
    (hC : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) a c x :
    ‖iteratedFDeriv ℝ m (fun y => f (a • y - c)) x‖ ≤ C * |a| ^ m := by
  let g : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hs : ContDiff ℝ ∞ (fun y => f (y - c)) := hf.comp (contDiff_id.sub contDiff_const)
  change ‖iteratedFDeriv ℝ m ((fun y => f (y - c)) ∘ g) x‖ ≤ _
  rw [g.iteratedFDeriv_comp_right hs x (mod_cast le_top)]
  calc
    ‖(iteratedFDeriv ℝ m (fun y => f (y - c)) (g x)).compContinuousLinearMap (fun _ => g)‖
        ≤ ‖iteratedFDeriv ℝ m (fun y => f (y - c)) (g x)‖ * ∏ _, ‖g‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ m f (g x - c)‖ * ‖g‖ ^ m := by
      rw [iteratedFDeriv_comp_sub]
      simp
    _ ≤ C * |a| ^ m :=
      mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg g) (show ‖g‖ ≤ |a| by
          apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a)
          intro y
          simp [g, norm_smul, norm_eq_abs]) m)
        (pow_nonneg (norm_nonneg g) _) ((norm_nonneg _).trans (hC x))

def logCoordinate (q : ℝ) : ℝ := -log q / log 2

/-- A single compact annular profile; its zero extension is smooth at zero. -/
def dyadicProfile (q : ℝ) : ℝ := if 0 < q then lineMask 0 (logCoordinate q) else 0

theorem dyadicProfile_support : support dyadicProfile = Ioo (1 / 2 : ℝ) 2 := by
  ext q
  by_cases hq : 0 < q
  · change (if 0 < q then lineMask 0 (logCoordinate q) else 0) ≠ 0 ↔ _
    rw [ite_eq_left hq, ← mem_support, lineMask_support]
    simpa using (fun {q : ℝ} hq ↦ show logCoordinate q ∈ Ioo (-1 : ℝ) 1 ↔ q ∈ Ioo (1 / 2 : ℝ) 2 by
        have h2 : 0 < log 2 := log_pos (by norm_num)
        have hA : log (1 / 2 : ℝ) = -log 2 := by aesop
        change (-1 < -log q / log 2 ∧ -log q / log 2 < 1) ↔ _
        rw [lt_div_iff₀ h2, div_lt_iff₀ h2]
        constructor <;> intro h
        · constructor
          · apply (log_lt_log_iff (by norm_num : (0 : ℝ) < 1 / 2) hq).1
            rw [hA]
            linarith [h.2]
          · simp_all [log_lt_log_iff]
        · have hl := (log_lt_log_iff (by norm_num : (0 : ℝ) < 1 / 2) hq).2 h.1
          have hu := (log_lt_log_iff hq (by norm_num : (0 : ℝ) < 2)).2 h.2
          rw [hA] at hl
          constructor <;> linarith) hq
  · simp [mem_support, dyadicProfile, ite_eq_right hq, ne_eq, not_true_eq_false, mem_Ioo,
        false_iff, not_and]
    intro hl
    exact (hq (by linarith : 0 < q)).elim

theorem dyadicProfile_smooth : ContDiff ℝ ∞ dyadicProfile := by
  apply contDiff_iff_contDiffAt.2
  intro q
  by_cases hq : 0 < q
  · have heq : dyadicProfile =ᶠ[𝓝 q] fun y => lineMask 0 (logCoordinate y) := by
      filter_upwards [Ioi_mem_nhds hq] with y hy
      exact ite_eq_left hy
    exact ((lineMask_smooth 0).contDiffAt.comp q
      (((contDiffAt_log.2 hq.ne').neg).div_const (log 2))).congr_of_eventuallyEq heq
  · have heq : dyadicProfile =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show q < (1 / 2 : ℝ) by linarith)] with y hy
      exact (fun {q : ℝ} (hq : q ≤ 1 / 2) ↦ show dyadicProfile q = 0 by
          by_contra h
          have hm : q ∈ support dyadicProfile := h
          rw [dyadicProfile_support] at hm
          exact (not_lt_of_ge hq) hm.1) hy.le
    exact contDiffAt_const.congr_of_eventuallyEq heq

theorem dyadicProfile_tsupport : tsupport dyadicProfile = Icc (1 / 2 : ℝ) 2 := by grind [tsupport, dyadicProfile_support, closure_Ioo]

def integerQ (n : ℤ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

theorem integerQ_pos n : 0 < integerQ n := rpow_pos_of_pos (by norm_num) _

theorem log_integerQ n : log (integerQ n) = -(n : ℝ) * log 2 :=
  log_rpow (by norm_num) _

theorem integerQ_nat (n : ℕ) : integerQ (n : ℤ) = ChartScales.Q n := by aesop

def dyadicMask (n : ℤ) (q : ℝ) : ℝ := dyadicProfile (q / integerQ n)

theorem dyadicMask_smooth n : ContDiff ℝ ∞ (dyadicMask n) :=
  dyadicProfile_smooth.comp (contDiff_id.div_const _)

theorem dyadicMask_eq_line n {q} (hq : 0 < q) :
    dyadicMask n q = lineMask n (logCoordinate q) := by
  unfold dyadicMask dyadicProfile
  rw [ite_eq_left (div_pos hq (integerQ_pos n)), (show logCoordinate (q / integerQ n) = logCoordinate q - (n : ℝ) by
      unfold logCoordinate
      rw [log_div hq.ne' (integerQ_pos n).ne', log_integerQ]
      field_simp [ne_of_gt (log_pos (by norm_num : (1 : ℝ) < 2))] ; ring), ← lineMask_eq_translate]

theorem dyadicMask_support n :
    support (dyadicMask n) = Ioo (integerQ n / 2) (2 * integerQ n) := by
  ext q
  change q / integerQ n ∈ support dyadicProfile ↔ _
  rw [dyadicProfile_support]
  simp [mem_Ioo]
  rw [lt_div_iff₀ (integerQ_pos n), div_lt_iff₀ (integerQ_pos n)]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem dyadicMask_tsupport n :
    tsupport (dyadicMask n) = Icc (integerQ n / 2) (2 * integerQ n) := by grind [tsupport, dyadicMask_support, closure_Ioo, integerQ_pos]

theorem dyadicMask_compactSupport n : HasCompactSupport (dyadicMask n) := by simp [HasCompactSupport, dyadicMask_tsupport, isCompact_Icc]

theorem dyadicMask_sum_sq {q} (hq : 0 < q) : (∑ᶠ n, dyadicMask n q ^ 2) = 1 := by
  simp_rw [dyadicMask_eq_line _ hq]
  exact lineMask_sum_sq _

/-- Dyadic local finiteness holds on the positive `q` domain. The supports
accumulate at zero, so no global local-finiteness claim is made there. -/
theorem dyadicMask_locallyFinite :
    LocallyFinite fun n => support (fun q : Ioi (0 : ℝ) => dyadicMask n q) := by
  convert! ((lineMask_locallyFinite.subset fun _ => subset_closure : LocallyFinite fun n => support (lineMask n)).preimage_continuous (((continuous_subtype_val.log (fun q => q.property.ne')).neg).div_const (log 2) : Continuous (fun q : Ioi (0 : ℝ) => logCoordinate q))) using 1
  funext n
  ext q
  change dyadicMask n q ≠ 0 ↔ lineMask n (logCoordinate q) ≠ 0
  rw [dyadicMask_eq_line n q.property]

theorem dyadicMask_zero_of_neg {q} (hq : 0 < q) (hq1 : q ≤ 1)
    {n} (hn : n < 0) : dyadicMask n q = 0 := by
  rw [dyadicMask_eq_line n hq]
  by_contra h
  have hm : logCoordinate q ∈ support (lineMask n) := h
  rw [lineMask_support] at hm
  have hl : logCoordinate q ≥ 0 := by
    unfold logCoordinate
    apply div_nonneg
    · exact neg_nonneg.2 (log_nonpos hq.le hq1)
    · exact (log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith [hm.2]

/-- After any chosen starting band, the retained bands partition the smaller
active range `0<q≤Q_N`. In particular one can retain only `n≥4`. -/
theorem dyadicMask_tail_sum_sq N {q} (hq : 0 < q) (hqN : q ≤ ChartScales.Q N) :
    (∑ᶠ n, dyadicMask ((n + N : ℕ) : ℤ) q ^ 2) = 1 := by
  rw [(show (fun n => dyadicMask ((n + N : ℕ) : ℤ) q ^ 2) =
      fun n : ℕ => dyadicMask (n : ℤ) (q / integerQ (N : ℤ)) ^ 2 by
      funext n
      rw [Nat.cast_add, (fun (n m : ℤ) q ↦ show dyadicMask (n + m) q = dyadicMask n (q / integerQ m) by
          simp only [dyadicMask, (fun (n m : ℤ) ↦ show integerQ (n + m) = integerQ n * integerQ m by simp only [integerQ, Int.cast_add, neg_add, rpow_add (by norm_num : (0 : ℝ) < 2)]), div_div, mul_comm])])]
  exact (fun {q : ℝ} hq (hq1 : q ≤ 1) ↦ show (∑ᶠ n : ℕ, dyadicMask (n : ℤ) q ^ 2) = 1 by
      let f : ℤ → ℝ := fun n => dyadicMask n q ^ 2
      calc
        (∑ᶠ n : ℕ, dyadicMask (n : ℤ) q ^ 2) = ∑ᶠ n ∈ range (fun j : ℕ => (j : ℤ)), f n :=
          (finsum_mem_range (f := f) (g := fun j : ℕ => (j : ℤ)) Int.ofNat_injective).symm
        _ = ∑ᶠ n ∈ (univ : Set ℤ), f n := by
          apply finsum_mem_inter_support_eq'
          intro n hn
          exact ⟨fun _ => mem_univ _, fun _ => (show ∀ n ∈ support f, n ∈ range (fun j : ℕ => (j : ℤ)) by
              intro n hn
              exact ⟨n.toNat, Int.toNat_of_nonneg (show 0 ≤ n by
                  by_contra h
                  exact hn (by simp [f, (dyadicMask_zero_of_neg hq hq1 (lt_of_not_ge h))]))⟩) n hn⟩
        _ = 1 := by rw [finsum_mem_univ]; exact dyadicMask_sum_sq hq) (div_pos hq (integerQ_pos _) : 0 < q / integerQ (N : ℤ)) (show q / integerQ (N : ℤ) ≤ 1 by
            apply (div_le_one (integerQ_pos _)).2
            simpa only [integerQ_nat] using hqN)

def nativeSpacing (n : ℕ) : ℝ := (ChartScales.S n ^ 3)⁻¹

theorem nativeSpacing_pos {n} (hn : 1 ≤ n) : 0 < nativeSpacing n := inv_pos.2 (pow_pos (ChartScales.S_pos hn) _)

/-- The actual three-coordinate partition at slow mesh `S_n^(-3)`. -/
def slowMask (n : ℕ) (k : SlotColoring.Grid) (x : SlotColoring.Position) : ℝ :=
  productMask (nativeSpacing n) k x

theorem slowMask_smooth n k : ContDiff ℝ ∞ (slowMask n k) :=
  productMask_smooth _ _

theorem slowMask_tsupport_subset {n} (hn : 1 ≤ n) k :
    tsupport (slowMask n k) ⊆ Set.pi univ (fun j =>
      Icc (nativeSpacing n * k j - nativeSpacing n) (nativeSpacing n * k j + nativeSpacing n)) :=
  productMask_tsupport_subset _ (nativeSpacing_pos hn) _

attribute [local simp] div_eq_mul_inv

/-- Every fixed jet costs the fixed power `S^(3m)`, uniformly in all grid nodes. -/
theorem slowMask_all_jet_bounds m :
    ∃ C, 0 < C ∧ ∀ n, 1 ≤ n → ∀ (k : SlotColoring.Grid) (x : SlotColoring.Position),
      ‖iteratedFDeriv ℝ m (slowMask n k) x‖ ≤ C * ChartScales.S n ^ (3 * m) := by
  obtain ⟨C, hC, hb⟩ := (fun (d m : ℕ) ↦ show ∃ C, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ (k : Fin d → ℤ) (x : Fin d → ℝ),
        ‖iteratedFDeriv ℝ m (productMask δ k) x‖ ≤ C / δ ^ m by
      obtain ⟨C, hC, hA⟩ := exists_uniform_jet_bound (productMask_smooth (d := d) 1 0)
        ((fun {d : ℕ} δ hδ (k : Fin d → ℤ) ↦ (((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_closure
            (productMask_tsupport_subset δ hδ k)) : HasCompactSupport (productMask δ k))) 1 zero_lt_one 0) m
      refine ⟨C, hC, fun δ hδ k x => ?_⟩
      rw [(funext ((fun {d : ℕ} δ k (x : Fin d → ℝ) ↦ show productMask δ k x = productMask 1 0 (δ⁻¹ • x - fun j => (k j : ℝ)) by
          unfold productMask gridMask
          apply Finset.prod_congr rfl
          intro j _
          rw [lineMask_eq_translate]
          simp [mul_comm]) δ k) : productMask δ k = fun y => productMask 1 0 (δ⁻¹ • y - fun j => (k j : ℝ)))]
      simpa [abs_inv, abs_of_pos hδ] using
        rescale_jet_bound (productMask_smooth 1 0) hA δ⁻¹ (fun j => (k j : ℝ)) x) 3 m
  refine ⟨C, hC, fun n hn k x => ?_⟩
  unfold slowMask
  simpa [nativeSpacing, ← pow_mul] using (hb (nativeSpacing n) (nativeSpacing_pos hn) k x)

/-- The manuscript's three physical-to-slow coordinate rescalings. -/
def slowCoordinates (D : ℝ) (n : ℕ) (x : SlotColoring.Position) : SlotColoring.Position :=
  fun j => x j / ChartScales.Q n ^ SlotColoring.axisExponent D j

def physicalSlowMask (D : ℝ) (n : ℕ) (k : SlotColoring.Grid) (x : SlotColoring.Position) : ℝ :=
  slowMask n k (slowCoordinates D n x)

theorem physicalSlowMask_sum_sq D n x :
    (∑ᶠ k, physicalSlowMask D n k x ^ 2) = 1 := by
  exact (fun x ↦ (((fun {d : ℕ} δ x ↦ show (∑ᶠ k : Fin d → ℤ, productMask δ k x ^ 2) = 1 by
      let F : Fin d → Finset ℤ := fun j => ((gridMask_locallyFinite δ).point_finite (x j)).toFinset
      have hF (j : Fin d) : support (fun k => gridMask δ k (x j) ^ 2) ⊆ F j := by aesop
      rw [finsum_eq_sum_of_support_subset _ (show support (fun k => productMask δ k x ^ 2) ⊆
          Fintype.piFinset F by
          intro k hk
          apply Fintype.mem_piFinset.2
          intro j
          apply hF j
          change gridMask δ (k j) (x j) ^ 2 ≠ 0
          exact pow_ne_zero 2 ((Finset.prod_ne_zero_iff.1 (fun hz => hk (by simp [hz]) : productMask δ k x ≠ 0)) j (Finset.mem_univ j)))]
      simp [productMask, ← Finset.prod_pow]
      rw [← Finset.prod_univ_sum F (fun j k => gridMask δ k (x j) ^ 2)]
      simp_rw [(fun j ↦ show (∑ k ∈ F j, gridMask δ k (x j) ^ 2) = 1 by
          rw [← finsum_eq_sum_of_support_subset _ (hF j)]
          exact (fun δ x ↦ (lineMask_sum_sq (x / δ) : (∑ᶠ k, gridMask δ k x ^ 2) = 1)) δ (x j))]
      exact Finset.prod_const_one) _ _) : (∑ᶠ k, slowMask n k x ^ 2) = 1)) _

theorem physicalSlowMask_locallyFinite D n :
    LocallyFinite fun k => support (physicalSlowMask D n k) := (((((fun {d : ℕ} (δ : ℝ) ↦ show LocallyFinite fun k : Fin d → ℤ => support (productMask δ k) by
      simp_rw [productMask_support]
      refine (fun {ι κ X : Type} [Fintype ι] [TopologicalSpace X]
          {U : ι → κ → Set X} (h : ∀ i, LocallyFinite (U i)) ↦ show LocallyFinite fun k : ι → κ => ⋂ i, U i (k i) by
          intro x
          choose V hV hfinite using fun i => h i x
          refine ⟨⋂ i, V i, Filter.iInter_mem.2 hV, (Set.Finite.pi' hfinite).subset ?_⟩
          rintro k ⟨y, hy, hyV⟩ i
          exact ⟨y, mem_iInter.1 hy i, mem_iInter.1 hyV i⟩) (U := fun j k =>
        (fun x : Fin d → ℝ => x j) ⁻¹' support (gridMask δ k)) ?_
      intro j
      exact (gridMask_locallyFinite δ).preimage_continuous (continuous_apply j)) _).closure : LocallyFinite fun k : SlotColoring.Grid => tsupport (slowMask n k))).subset fun _ => subset_closure : LocallyFinite fun k => support (slowMask n k)).preimage_continuous ((show ContDiff ℝ ∞ (slowCoordinates D n) by
      apply contDiff_pi.2
      intro j
      exact (contDiff_apply ℝ ℝ j).div_const _)).continuous

theorem physicalSlowMask_tsupport_smallBox D {n} (hn : 1 ≤ n)
    k :
    tsupport (physicalSlowMask D n k) ⊆ Set.pi univ (fun j =>
      Icc (SlotColoring.width D j n * k j - SlotColoring.width D j n)
        (SlotColoring.width D j n * k j + SlotColoring.width D j n)) := by
  apply closure_minimal
  · intro x hx j _
    have hs : slowCoordinates D n x ∈ support (productMask (nativeSpacing n) k) := hx
    rw [productMask_support] at hs
    have hj := mem_iInter.1 hs j
    change x j / ChartScales.Q n ^ SlotColoring.axisExponent D j ∈
      support (gridMask (nativeSpacing n) (k j)) at hj
    rw [gridMask_support _ (nativeSpacing_pos hn)] at hj
    have hp : 0 < ChartScales.Q n ^ SlotColoring.axisExponent D j :=
      rpow_pos_of_pos (ChartScales.Q_pos n) _
    have hlo := (lt_div_iff₀ hp).1 hj.1
    have hhi := (div_lt_iff₀ hp).1 hj.2
    change x j ∈ Icc (SlotColoring.width D j n * k j - SlotColoring.width D j n)
      (SlotColoring.width D j n * k j + SlotColoring.width D j n)
    rw [(show SlotColoring.width D j n =
        ChartScales.Q n ^ SlotColoring.axisExponent D j * nativeSpacing n by
        unfold SlotColoring.width
        rw [SlotColoring.spacing_eq_scaled_mesh]
        simp [ChartScales.Q, nativeSpacing, ChartScales.S, one_div])]
    constructor <;> linarith
  · exact (isCompact_univ_pi fun _ => isCompact_Icc).isClosed

/-- The constructed masks fit inside the exact enlarged boxes already colored
in `SlotColoring`, for either pulse sign. -/
theorem physicalSlowMask_tsupport_subset_physicalBox D {n} (hn : 1 ≤ n)
    k sign :
    tsupport (physicalSlowMask D n k) ⊆ SlotColoring.physicalBox D (n, k, sign) := by
  intro x hx j
  have hj := physicalSlowMask_tsupport_smallBox D hn k hx j (mem_univ j)
  have hp := SlotColoring.width_pos D j hn
  change |x j - SlotColoring.width D j n * (k j : ℝ)| ≤ 2 * SlotColoring.width D j n
  rw [abs_le]
  constructor <;> linarith [hj.1, hj.2]

theorem locallyFinite_pair_inter {ι κ X} [TopologicalSpace X]
    {U : ι → Set X} {V : ι → κ → Set X}
    (hU : LocallyFinite U) (hV : ∀ i, LocallyFinite (V i)) :
    LocallyFinite fun p : ι × κ => U p.1 ∩ V p.1 p.2 := by
  classical
  intro x
  obtain ⟨B, hB, hfB⟩ := hU x
  choose W hW hfW using fun i => hV i x
  let F : Finset ι := hfB.toFinset
  let P : Finset (ι × κ) := F.biUnion fun i => (hfW i).toFinset.image fun k => (i, k)
  refine ⟨B ∩ ⋂ i ∈ F, W i, inter_mem hB ((biInter_finset_mem F).2 (fun i _ => hW i)),
    P.finite_toSet.subset ?_⟩
  rintro ⟨i, k⟩ ⟨y, ⟨hyU, hyV⟩, hyB, hyW⟩
  have hi : i ∈ F := hfB.mem_toFinset.2 ⟨y, hyU, hyB⟩
  apply Finset.mem_biUnion.2
  refine ⟨i, hi, Finset.mem_image.2 ⟨k, ?_, rfl⟩⟩
  exact (hfW i).mem_toFinset.2 ⟨y, hyV, mem_iInter₂.1 hyW i hi⟩

/-- Finite support makes an ordinary sum over pairs equal its iterated sum. -/
theorem finsum_pair_eq {ι κ : Type*} {f : ι × κ → ℝ} (hf : (support f).Finite) :
    (∑ᶠ p, f p) = ∑ᶠ i, ∑ᶠ k, f (i, k) :=
  finsum_curry f hf

end NavierStokes.SquaredPartition
