module

public import NavierStokes.RadialPullback
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FinCases
open Real

@[expose] public section

/-!
# Four genuine polar charts with uniform finite-jet bounds

The globally smooth functions constructed below equal the actual local polar
inverse on neighborhoods of four compact sectors. Their global extensions
are not asserted to be a global choice of angle.
-/

noncomputable section

namespace NavierStokes.PolarCharts

open Set Filter Function
open scoped ContDiff Topology BigOperators

abbrev Plane := ℝ × ℝ
abbrev Index := Fin 4

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

/-- Rotation by the negative of the chart offset. -/
noncomputable def rotate (j : Index) (p : Plane) : Plane :=
  ![(p.1, p.2), (p.2, -p.1), (-p.1, -p.2), (-p.2, p.1)] j

noncomputable def unrotate (j : Index) (p : Plane) : Plane :=
  ![(p.1, p.2), (-p.2, p.1), (-p.1, -p.2), (p.2, -p.1)] j

noncomputable def offset (j : Index) : ℝ :=
  ![0, Real.pi / 2, Real.pi, Real.pi + Real.pi / 2] j

theorem rotate_contDiff j : ContDiff ℝ ∞ (rotate j) := by
  unfold rotate
  fin_cases j
  · exact (contDiff_id : ContDiff ℝ ∞ (fun p : Plane => p))
  · simpa [rotate] using
      (contDiff_snd.prodMk contDiff_fst.neg : ContDiff ℝ ∞ (fun p : Plane => (p.2, -p.1)))
  · simpa [rotate] using
      (contDiff_fst.neg.prodMk contDiff_snd.neg : ContDiff ℝ ∞ (fun p : Plane => (-p.1, -p.2)))
  · simpa using
      (contDiff_snd.neg.prodMk contDiff_fst : ContDiff ℝ ∞ (fun p : Plane => (-p.2, p.1)))

noncomputable def radius (p : Plane) : ℝ := sqrt (p.1 ^ 2 + p.2 ^ 2)

theorem radius_nonneg p : 0 ≤ radius p := sqrt_nonneg _

theorem radius_sq p : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  sq_sqrt (by positivity)

theorem radius_continuous : Continuous radius :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

theorem norm_le_radius p : ‖p‖ ≤ radius p := by
  rw [Prod.norm_def, norm_eq_abs, norm_eq_abs]
  apply max_le <;> have h := radius_sq p
  · have ha := abs_nonneg p.1
    have hr := radius_nonneg p
    nlinarith [sq_abs p.1, sq_nonneg p.2]
  · have ha := abs_nonneg p.2
    have hr := radius_nonneg p
    nlinarith [sq_abs p.2, sq_nonneg p.1]

theorem radius_le_two_norm p : radius p ≤ 2 * ‖p‖ := by
  have hx2 := sq_le_sq₀ (abs_nonneg p.1) (norm_nonneg p) |>.2 (show |p.1| ≤ ‖p‖ by
      simpa [Prod.norm_def, norm_eq_abs] using
        (le_max_left |p.1| |p.2|))
  have hy2 := sq_le_sq₀ (abs_nonneg p.2) (norm_nonneg p) |>.2 (show |p.2| ≤ ‖p‖ by
      simpa [Prod.norm_def, norm_eq_abs] using
        (le_max_right |p.1| |p.2|))
  have hr := radius_nonneg p
  have hn := norm_nonneg p
  nlinarith [radius_sq p, sq_abs p.1, sq_abs p.2, sq_nonneg ‖p‖]

theorem radius_pos_of_fst_pos {p} (hp : 0 < p.1) : 0 < radius p := by
  apply sqrt_pos.2
  nlinarith [sq_nonneg p.2]

theorem radius_rotate j p : radius (rotate j p) = radius p := by
  simp [radius, (fun j p ↦ show (rotate j p).1 ^ 2 + (rotate j p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 by fin_cases j <;> simp [rotate] <;> ring)]

/-- The genuine Cartesian map, with radius in the first coordinate. -/
noncomputable def polar (q : Plane) : Plane :=
  (q.1 * cos q.2, q.1 * sin q.2)

theorem polar_contDiff : ContDiff ℝ ∞ polar :=
  (contDiff_fst.mul contDiff_snd.cos).prodMk (contDiff_fst.mul contDiff_snd.sin)

theorem radius_polar r θ : radius (polar (r, θ)) = |r| := by
  simp [radius, polar, (show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by nlinarith [sin_sq_add_cos_sq θ]), sqrt_sq_eq_abs]

theorem polar_add_offset j r θ :
    polar (r, θ + offset j) = unrotate j (polar (r, θ)) := by
  fin_cases j <;> ext <;> simp [polar, offset, unrotate, cos_add, sin_add]

noncomputable def baseChart (p : Plane) : Plane :=
  (radius p, arctan (p.2 / p.1))

theorem polar_baseChart {p} (hp : 0 < p.1) : polar (baseChart p) = p := by
  ext <;> simp [polar, baseChart, cos_arctan, sin_arctan, (show sqrt (1 + (p.2 / p.1) ^ 2) = radius p / p.1 by
      rw [show 1 + (p.2 / p.1) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / p.1 ^ 2 by
        field_simp]
      rw [sqrt_div (by positivity), sqrt_sq_eq_abs, abs_of_pos hp]
      rfl)] <;>
    field_simp [hp.ne', (radius_pos_of_fst_pos hp).ne']

theorem baseChart_polar {r θ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : baseChart (polar (r, θ)) = (r, θ) := by
  ext
  · exact (radius_polar r θ).trans (abs_of_pos hr)
  · simp [baseChart, polar, (show (r * sin θ) / (r * cos θ) = tan θ by rw [mul_div_mul_left _ _ hr.ne', tan_eq_sin_div_cos])]
    exact arctan_tan hθ.1 hθ.2

/-- A local angle in the interval centered at the fixed chart offset. -/
noncomputable def localChart (j : Index) (p : Plane) : Plane :=
  ((baseChart (rotate j p)).1, (baseChart (rotate j p)).2 + offset j)

theorem localChart_apply j p :
    localChart j p = (radius p,
      arctan ((rotate j p).2 / (rotate j p).1) + offset j) := by simp [localChart, baseChart, radius_rotate]

theorem polar_localChart j {p} (hp : 0 < (rotate j p).1) :
    polar (localChart j p) = p := by
  rw [localChart, polar_add_offset, Prod.eta, polar_baseChart hp, (fun j p ↦ show unrotate j (rotate j p) = p by fin_cases j <;> simp [rotate, unrotate])]

theorem localChart_polar j {r θ} (hr : 0 < r)
    (hθ : θ - offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    localChart j (polar (r, θ)) = (r, θ) := by
  rw [localChart, (show rotate j (polar (r, θ)) = polar (r, θ - offset j) by
      conv_lhs => arg 2; arg 1; arg 2; rw [show θ = (θ - offset j) + offset j by ring]
      rw [polar_add_offset, (fun j p ↦ show rotate j (unrotate j p) = p by fin_cases j <;> simp [rotate, unrotate])]), baseChart_polar hr hθ]
  simp

/-- The original normalized compact annulus uses the product norm. -/
noncomputable def annulus (a b : ℝ) : Set Plane :=
  Metric.closedBall 0 b ∩ {p | a ≤ ‖p‖}

/-- Compact sectors are strictly inside their chart domains. -/
noncomputable def sector (a b : ℝ) (j : Index) : Set Plane :=
  Metric.closedBall 0 b ∩ {p | a / 2 ≤ (rotate j p).1}

noncomputable def chartDomain (a : ℝ) (j : Index) : Set Plane :=
  {p | a / 4 < (rotate j p).1}

theorem chartDomain_open a j : IsOpen (chartDomain a j) :=
  isOpen_lt continuous_const (rotate_contDiff j).continuous.fst

theorem sector_subset_chartDomain {a b} (ha : 0 < a) j :
    sector a b j ⊆ chartDomain a j := by
  intro p hp
  have hs : a / 2 ≤ (rotate j p).1 := hp.2
  change a / 4 < (rotate j p).1
  linarith

theorem exists_rotate_fst_ge {a} {p} (hp : a ≤ ‖p‖) :
    ∃ j, a ≤ (rotate j p).1 := by
  rcases (show a ≤ |p.1| ∨ a ≤ |p.2| by simpa [Prod.norm_def, norm_eq_abs, le_max_iff] using hp) with hx | hy
  · by_cases hp : 0 ≤ p.1
    · exact ⟨0, by simpa [rotate, abs_of_nonneg hp] using hx⟩
    · exact ⟨2, by simpa [rotate, abs_of_neg (lt_of_not_ge hp)] using hx⟩
  · by_cases hp : 0 ≤ p.2
    · exact ⟨1, by simpa [rotate, abs_of_nonneg hp] using hy⟩
    · exact ⟨3, by simpa [rotate, abs_of_neg (lt_of_not_ge hp)] using hy⟩

theorem annulus_covered {a b} (ha : 0 < a) {p} (hp : p ∈ annulus a b) :
    ∃ j, p ∈ sector a b j := by
  obtain ⟨j, hj⟩ := exists_rotate_fst_ge hp.2
  refine ⟨j, hp.1, ?_⟩
  change a / 2 ≤ (rotate j p).1
  linarith

/-- A concrete global extension of the base polar chart. -/
noncomputable def extendedBase (a : ℝ) (p : Plane) : Plane :=
  (sqrt (RadialPullback.positiveRadius (a ^ 2 / 32) (p.1 ^ 2 + p.2 ^ 2)),
    arctan (p.2 / RadialPullback.positiveRadius (a / 8) p.1))

theorem extendedBase_contDiff {a} (ha : 0 < a) : ContDiff ℝ ∞ (extendedBase a) := (((RadialPullback.positiveRadius_contDiff _).comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)) : ContDiff ℝ ∞ (fun p : Plane =>
      RadialPullback.positiveRadius (a ^ 2 / 32) (p.1 ^ 2 + p.2 ^ 2))).sqrt (fun p => (RadialPullback.positiveRadius_pos (by positivity) _).ne')).prodMk
    ((contDiff_snd.div ((RadialPullback.positiveRadius_contDiff _).comp contDiff_fst : ContDiff ℝ ∞ (fun p : Plane => RadialPullback.positiveRadius (a / 8) p.1)) (fun p => (RadialPullback.positiveRadius_pos (by positivity) _).ne')).arctan)

theorem extendedBase_eq {a} (ha : 0 < a) {p} (hp : a / 4 < p.1) :
    extendedBase a p = baseChart p := by
  simp [extendedBase, baseChart, radius,
    RadialPullback.positiveRadius_eq_self (by positivity : 0 < a ^ 2 / 32) (show 2 * (a ^ 2 / 32) ≤ p.1 ^ 2 + p.2 ^ 2 by
        have hxp : 0 < p.1 := by linarith
        nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - a / 4)]),
    RadialPullback.positiveRadius_eq_self (by positivity : 0 < a / 8) (show 2 * (a / 8) ≤ p.1 by linarith)]

/-- Globally smooth chart extension; its polar inverse meaning is local. -/
noncomputable def chart (a : ℝ) (j : Index) (p : Plane) : Plane :=
  ((extendedBase a (rotate j p)).1, (extendedBase a (rotate j p)).2 + offset j)

theorem chart_contDiff {a} (ha : 0 < a) j : ContDiff ℝ ∞ (chart a j) :=
  (((extendedBase_contDiff ha).comp (rotate_contDiff j)).fst).prodMk
    ((((extendedBase_contDiff ha).comp (rotate_contDiff j)).snd).add contDiff_const)

theorem chart_eq_localChart {a} (ha : 0 < a) j {p}
    (hp : p ∈ chartDomain a j) : chart a j p = localChart j p := by
  simp [chart, extendedBase_eq ha hp, localChart]

theorem polar_chart {a} (ha : 0 < a) j {p}
    (hp : p ∈ chartDomain a j) : polar (chart a j p) = p := by
  rw [chart_eq_localChart ha j hp]
  apply polar_localChart
  dsimp [chartDomain] at hp
  linarith

theorem chart_polar {a} (ha : 0 < a) j {r θ}
    (hr : 0 < r) (hθ : θ - offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hp : polar (r, θ) ∈ chartDomain a j) : chart a j (polar (r, θ)) = (r, θ) := by
  rw [chart_eq_localChart ha j hp, localChart_polar j hr hθ]

/-- A single constant bounds all actual jets up to the given order for all
four explicit chart extensions on the fixed closed ball. -/
theorem chart_finiteJets_uniform {a} (ha : 0 < a) b m :
    ∃ C, 1 ≤ C ∧ ∀ j, ∀ k ≤ m, ∀ p ∈ Metric.closedBall (0 : Plane) b,
      ‖iteratedFDeriv ℝ k (chart a j) p‖ ≤ C := by
  choose B hB using (fun (i : Index × Fin (m + 1)) ↦ ((isCompact_closedBall (0 : Plane) b).exists_bound_of_continuousOn
      (((chart_contDiff ha i.1).continuous_iteratedFDeriv (nat_le_smooth i.2)).continuousOn) : ∃ C,
      ∀ p ∈ Metric.closedBall (0 : Plane) b,
        ‖iteratedFDeriv ℝ (i.2 : ℕ) (chart a i.1) p‖ ≤ C))
  refine ⟨1 + ∑ i, |B i|, ?_, ?_⟩
  · simp [Finset.sum_nonneg, abs_nonneg]
  · intro j k hk p hp
    let i : Index × Fin (m + 1) := (j, ⟨k, by omega⟩)
    have hs : |B i| ≤ ∑ v, |B v| :=
      Finset.single_le_sum (fun v _ => abs_nonneg (B v)) (Finset.mem_univ i)
    exact (hB i p hp).trans ((le_abs_self (B i)).trans (by linarith))

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Scaling

noncomputable def scalePlane (Q : ℝ) : Plane →L[ℝ] Plane :=
  Q ^ (-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ Plane

@[simp] theorem scalePlane_apply Q p :
    scalePlane Q p = Q ^ (-(1 / 2 : ℝ)) • p := rfl

theorem rotate_smul j (c : ℝ) p : rotate j (c • p) = c • rotate j p := by
  fin_cases j <;> ext <;> simp [rotate]

theorem radius_smul {c} (hc : 0 < c) p : radius (c • p) = c * radius p := by
  simp [radius, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs, abs_of_pos hc]

theorem localChart_smul j {c} (hc : 0 < c) p :
    localChart j (c • p) = (c * (localChart j p).1, (localChart j p).2) := by
  simp [localChart_apply, radius_smul hc, rotate_smul, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-- Any function periodic in its angular coordinate has the same chart value.
This applies to integer angular harmonics, not to an unexponentiated phase. -/
theorem localChart_periodic_agree {V} (f : Plane → V)
    (hf : ∀ r, Periodic (fun θ => f (r, θ)) (2 * Real.pi))
    i j {p} (hi : 0 < (rotate i p).1) (hj : 0 < (rotate j p).1) :
    f (localChart i p) = f (localChart j p) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (localChart i p).2 - (localChart j p).2 = 2 * Real.pi * n := by
    have hr : radius p ≠ 0 := by
      rw [← radius_rotate i p]
      exact (radius_pos_of_fst_pos hi).ne'
    have hxi := congrArg Prod.fst (polar_localChart i hi)
    have hxj := congrArg Prod.fst (polar_localChart j hj)
    have hyi := congrArg Prod.snd (polar_localChart i hi)
    have hyj := congrArg Prod.snd (polar_localChart j hj)
    simp [localChart_apply] at hxi hxj hyi hyj
    exact Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj (show cos (localChart i p).2 = cos (localChart j p).2 by
        apply mul_left_cancel₀ hr
        exact hxi.trans hxj.symm) (show sin (localChart i p).2 = sin (localChart j p).2 by
        apply mul_left_cancel₀ hr
        exact hyi.trans hyj.symm))
  rw [← Prod.eta (localChart i p), ← Prod.eta (localChart j p), (show (localChart i p).1 = radius p by simp [localChart_apply]), (show (localChart j p).1 = radius p by simp [localChart_apply]), (show (localChart i p).2 = (localChart j p).2 + n * (2 * Real.pi) by linarith [hn])]
  exact (((hf (radius p)).int_mul n) (localChart j p).2)

theorem chart_periodic_agree {V} {a} (ha : 0 < a) (f : Plane → V)
    (hf : ∀ r, Periodic (fun θ => f (r, θ)) (2 * Real.pi))
    i j {p} (hi : p ∈ chartDomain a i) (hj : p ∈ chartDomain a j) :
    f (chart a i p) = f (chart a j p) := by
  rw [chart_eq_localChart ha i hi, chart_eq_localChart ha j hj]
  apply localChart_periodic_agree f hf i j
  · have h : a / 4 < (rotate i p).1 := hi
    linarith
  · have h : a / 4 < (rotate j p).1 := hj
    linarith

end NavierStokes.PolarCharts
