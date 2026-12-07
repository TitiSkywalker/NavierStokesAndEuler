module

public import NavierStokes.PressureDatum
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Tactic.Linarith.Preprocessing
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The fixed real natural-axis data

The small parameters are quantitative. The unique zero of `H` is proved,
not postulated. The pressure is an input with explicit real smoothness,
negativity, and derivative-sign hypotheses; its construction and complex
analytic estimates are separate results.
-/

noncomputable section

namespace NavierStokes.NaturalAxisData

open Set
open scoped ContDiff Topology

def D (h : ℝ) : ℝ := 1 / 2 - h
def A (h : ℝ) : ℝ := 1 / 2 + h
def d (η : ℝ) : ℝ := 1 - η ^ 2
def L (h η : ℝ) : ℝ := 1 - 2 * h * η ^ 2
def U (j η : ℝ) : ℝ := 4 * η + j
def H (h j η : ℝ) : ℝ := D h * η + d η * U j η
def W (h j η : ℝ) : ℝ := 1 - 4 * d η - 2 * D h * η * U j η
def Z (h j : ℝ) (P : ℝ → ℝ) (η : ℝ) : ℝ :=
  -A h * (1 - 2 * η * U j η) * U j η - H h j η * 4 -
    d η * deriv P η + 4 * A h * η * P η

def chi (h j σ η : ℝ) : ℝ := (H h j η) ^ 2 / ((H h j η) ^ 2 + σ ^ 2)

/-- A concrete range of choices permitted by the manuscript's smallness order. -/
structure SmallParameters (h j : ℝ) : Prop where
  h_pos : 0 < h
  h_le : h ≤ 1 / 1000
  j_pos : 0 < j
  j_le : j ≤ 1 / 1000

theorem D_bounds {h j : ℝ} (p : SmallParameters h j) :
    499 / 1000 ≤ D h ∧ D h < 1 / 2 := by
  unfold D
  constructor <;> linarith [p.h_pos, p.h_le]

theorem D_pos {h j : ℝ} (p : SmallParameters h j) : 0 < D h := by
  linarith [(D_bounds p).1]

theorem d_nonneg {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : 0 ≤ d η := by
  have hp := mul_nonneg (sub_nonneg.mpr hη.2)
    (show 0 ≤ η + 1 by linarith [hη.1])
  unfold d
  linarith

theorem L_lower_bound {h j η : ℝ} (p : SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 499 / 500 ≤ L h η := by
  have hp := mul_nonneg p.h_pos.le (d_nonneg hη)
  dsimp [d, L] at *
  linarith [p.h_le]

theorem L_pos {h j η : ℝ} (p : SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 0 < L h η := by
  linarith [L_lower_bound p hη]

theorem neg_W_formula (h j η : ℝ) :
    -W h j η = 3 - 8 * h * η ^ 2 + 2 * D h * j * η := by
  unfold W U d D
  ring

/-- The proof gives 2.991, stronger than the manuscript's 2.8. -/
theorem neg_W_lower_bound {h j η : ℝ} (p : SmallParameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) : 2991 / 1000 ≤ -W h j η := by
  have hDj : 0 ≤ 2 * D h * j :=
    mul_nonneg (mul_nonneg (by norm_num) (D_pos p).le) p.j_pos.le
  have hDjle : 2 * D h * j ≤ j := by
    linarith [mul_nonneg (show 0 ≤ 1 - 2 * D h by linarith [(D_bounds p).2]) p.j_pos.le]
  have hηDj : -(2 * D h * j) ≤ 2 * D h * j * η := by
    linarith [mul_nonneg hDj (show 0 ≤ η + 1 by linarith [hη.1])]
  have hhη : h * η ^ 2 ≤ h := by
    have hp := mul_nonneg p.h_pos.le (d_nonneg hη)
    dsimp [d] at hp
    linarith
  rw [neg_W_formula]
  linarith [p.h_le, p.j_le]

theorem H_contDiff (h j : ℝ) : ContDiff ℝ ∞ (H h j) := by
  unfold H U d
  exact (contDiff_const.mul contDiff_id).add
    ((contDiff_const.sub (contDiff_id.pow 2)).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem H_at_left (h j : ℝ) : H h j (-j / 4) = -(D h * j) / 4 := by
  unfold H U d
  ring

theorem H_at_right (h j : ℝ) :
    H h j (-j / 5) = (j / 5) * (1 - D h - j ^ 2 / 25) := by
  unfold H U d
  ring

theorem cross_identity (h j x y : ℝ) :
    H h j x * d y - H h j y * d x =
      (x - y) * (D h * (1 + x * y) + 4 * d x * d y) := by
  unfold H U d
  ring

/-- Real pressure hypotheses provided by the separately constructed datum.
The derivative-sign condition is weak, so zero derivative is permitted. -/
structure PressureData (P : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  negative : ∀ η ∈ Icc (-1 : ℝ) 1, P η ≤ -1
  derivative_sign : ∀ η ∈ Icc (-1 : ℝ) 1, 0 ≤ η * deriv P η

theorem PressureData.deriv_nonpos {P : ℝ → ℝ} (pP : PressureData P)
    {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) (hn : η < 0) : deriv P η ≤ 0 := by
  by_contra hp
  have hm := mul_neg_of_neg_of_pos hn (lt_of_not_ge hp)
  exact (not_lt_of_ge (pP.derivative_sign η hη)) hm

theorem Z_continuous (h j : ℝ) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    Continuous (Z h j P) := by
  have hc : Continuous P := hP.continuous
  have hd : Continuous (deriv P) := hP.continuous_deriv
    (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  unfold Z H U d
  fun_prop

theorem chi_contDiff (h j : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (chi h j σ) := by
  unfold chi
  apply ((H_contDiff h j).pow 2).div (((H_contDiff h j).pow 2).add contDiff_const)
  intro η
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hσ))

theorem chi_bounds (h j : ℝ) {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    0 ≤ chi h j σ η ∧ chi h j σ η < 1 := by
  have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hden : 0 < (H h j η) ^ 2 + σ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hsq
  constructor
  · exact div_nonneg (sq_nonneg _) hden.le
  · exact (div_lt_one hden).mpr (lt_add_of_pos_right _ hsq)

/-- The actual integral pressure datum satisfies the real axis hypotheses.
The ideal-prefix amplitude `B ≥ 2` suffices uniformly on `[-1,1]`. -/
theorem pressureData_of_ideal_prefix {g a : ℝ → ℝ} {cap B : ℝ}
    (hp : PressureDatum.Admissible g a cap) (hB : 2 ≤ B)
    (hg : ∀ y ≤ 0, g y = B ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) :
    PressureData (PressureDatum.pressure g a) := by
  have hBpos : 0 < B := by linarith
  have hmass := PressureDatum.exponent_mass_pos_of_ideal_prefix hp hBpos hg ha
  refine ⟨PressureDatum.pressure_contDiff hp, ?_, ?_⟩
  · intro η hη
    have hηsq : η ^ 2 ≤ 1 := by
      have hd := d_nonneg hη
      dsimp [d] at hd
      linarith
    have hden : 0 < 1 + η ^ 2 := by positivity
    have hi : 1 / 2 ≤ (1 + η ^ 2)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hden).mpr
      linarith
    have hisq : (1 / 4 : ℝ) ≤ ((1 + η ^ 2)⁻¹) ^ 2 := by
      linarith [sq_nonneg ((1 + η ^ 2)⁻¹ - 1 / 2)]
    have hBsq : (4 : ℝ) ≤ B ^ 2 := by nlinarith
    have hprod : (1 : ℝ) ≤ B ^ 2 * ((1 + η ^ 2)⁻¹) ^ 2 := by
      have hm := mul_le_mul hBsq hisq (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg B)
      linarith
    have hpressure := PressureDatum.pressure_le_of_ideal_prefix hp hg ha η
    linarith
  · intro η hη
    rcases lt_trichotomy η 0 with hn | rfl | hpη
    · exact (mul_pos_of_neg_of_neg hn (PressureDatum.deriv_pressure_neg hp hmass hn)).le
    · simp
    · exact (mul_pos hpη (PressureDatum.deriv_pressure_pos hp hmass hpη)).le

end NavierStokes.NaturalAxisData
