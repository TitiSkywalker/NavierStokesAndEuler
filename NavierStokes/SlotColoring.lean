module

public import NavierStokes.SlotGeometry
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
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
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Zify
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
open Real

@[expose] public section

/-!
# Physical grid labels, bounded degree, and an explicit finite coloring

Labels consist of a dyadic level, three integer grid coordinates, and a sign.
The physical mesh at exponent `a` is `2^(-n*a)/n^6`, namely the mesh
`S_n^-3` with `S_n=n²`, rescaled by `Q_n^a` with `Q_n=2^-n`.
Closed boxes of two mesh widths include the fixed small enlargement of the
one-mesh supports in the manuscript.
-/

noncomputable section

namespace NavierStokes.SlotColoring

open Set
open scoped BigOperators

abbrev Grid := Fin 3 → ℤ
abbrev Position := Fin 3 → ℝ
abbrev Label := ℕ × (Grid × Bool)

def dyadicQ (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

def spacing (a : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ) * a) / (n : ℝ) ^ 6

theorem spacing_eq_scaled_mesh a n :
    spacing a n = dyadicQ n ^ a * (1 / (((n : ℝ) ^ 2) ^ 3)) := by
  unfold spacing dyadicQ
  rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp [← pow_mul]
  norm_num
  ring

theorem spacing_pos a {n} (hn : 1 ≤ n) : 0 < spacing a n := div_pos (rpow_pos_of_pos (by norm_num) _) (pow_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n) _)

def axisExponent (D : ℝ) : Fin 3 → ℝ := ![1 / 2, D, 1]
def width (D : ℝ) (j : Fin 3) (n : ℕ) : ℝ := spacing (axisExponent D j) n
private def ratioBound (D : ℝ) : ℝ := (5 : ℝ) ^ 6 * (2 : ℝ) ^ (4 * (1 + |D|))

theorem width_pos D j {n} (hn : 1 ≤ n) : 0 < width D j n :=
  spacing_pos _ hn

def physicalBox (D : ℝ) (L : Label) : Set Position :=
  {x | ∀ j, |x j - width D j L.1 * (L.2.1 j : ℝ)| ≤ 2 * width D j L.1}

/-- The exact enlarged-box interaction relation used for coloring. -/
structure Adj (D : ℝ) (L M : Label) : Prop where
  left_positive : 1 ≤ L.1
  right_positive : 1 ≤ M.1
  distinct : L ≠ M
  left_level_le : L.1 ≤ M.1 + 4
  right_level_le : M.1 ≤ L.1 + 4
  overlap : (physicalBox D L ∩ physicalBox D M).Nonempty

theorem overlapping_centers D L M
    (hov : (physicalBox D L ∩ physicalBox D M).Nonempty) j :
    |width D j L.1 * (L.2.1 j : ℝ) - width D j M.1 * (M.2.1 j : ℝ)| ≤
      2 * (width D j L.1 + width D j M.1) := by
  obtain ⟨x, hx, hy⟩ := hov
  have hA := abs_sub_le (width D j L.1 * (L.2.1 j : ℝ)) (x j)
    (width D j M.1 * (M.2.1 j : ℝ))
  rw [abs_sub_comm (width D j L.1 * (L.2.1 j : ℝ)) (x j)] at hA
  linarith [hx j, hy j]

theorem same_level_grid_gap D L M (hn : 1 ≤ L.1)
    (hl : L.1 = M.1) (hov : (physicalBox D L ∩ physicalBox D M).Nonempty) j :
    |L.2.1 j - M.2.1 j| ≤ (4 : ℤ) := by
  have h := overlapping_centers D L M hov j
  rw [← hl, ← mul_sub, abs_mul, abs_of_pos (width_pos D j hn)] at h
  have hr : |(L.2.1 j : ℝ) - (M.2.1 j : ℝ)| ≤ 4 := by
    nlinarith [width_pos D j hn]
  exact_mod_cast hr

def intColor (z : ℤ) : Fin 5 :=
  ⟨(z % 5).toNat, by
    have h0 := Int.emod_nonneg z (by norm_num : (5 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 5)
    omega⟩

abbrev Palette := Fin 9 × ((Fin 3 → Fin 5) × Bool)

def colorData (L : Label) : Palette :=
  (⟨L.1 % 9, Nat.mod_lt _ (by norm_num)⟩, (fun j => intColor (L.2.1 j), L.2.2))

theorem palette_card : Fintype.card Palette = 2250 := by aesop

/-- This is a constructed coloring, not a coloring hypothesis. -/
theorem colorData_proper D {L M} (h : Adj D L M) : colorData L ≠ colorData M := by
  intro hc
  have hA := congrArg (fun c => c.1.val) hc
  change L.1 % 9 = M.1 % 9 at hA
  have hl : L.1 = M.1 := by grind [h.left_level_le, h.right_level_le]
  have hg : L.2.1 = M.2.1 := by
    funext j
    apply (fun {z w : ℤ} (hc : intColor z = intColor w)
      (hd : |z - w| ≤ 4) ↦ show z = w by
        have hv := congrArg Fin.val hc
        dsimp [intColor] at hv
        have hz0 := Int.emod_nonneg z (by norm_num : (5 : ℤ) ≠ 0)
        have hw0 := Int.emod_nonneg w (by norm_num : (5 : ℤ) ≠ 0)
        have hB := abs_le.1 hd
        omega)
    · exact congrArg (fun c => c.2.1 j) hc
    · exact same_level_grid_gap D L M h.left_positive hl h.overlap j
  have hs : L.2.2 = M.2.2 := congrArg (fun c => c.2.2) hc
  exact h.distinct (Prod.ext hl (Prod.ext hg hs))

def color (L : Label) : Fin (Fintype.card Palette) := (Fintype.equivFin Palette) (colorData L)

theorem color_proper D {L M} (h : Adj D L M) : color L ≠ color M := by
  intro hc
  exact colorData_proper D h ((Fintype.equivFin Palette).injective hc)

/-- The expanding eigenvalue of the actual covering matrix. -/
def coverGrowth : ℝ := 4 + sqrt 2

theorem log_coverGrowth_pos : 0 < log coverGrowth := by
  apply log_pos
  unfold coverGrowth
  linarith [sqrt_nonneg (2 : ℝ)]

/-- The real expression whose floor defines the manuscript's native index. -/
def nativeArgument (h : ℝ) (n : ℕ) : ℝ :=
  log (dyadicQ n ^ (-1 - h) / (n : ℝ) ^ 2) / log coverGrowth

def nativeIndex (h : ℝ) (n : ℕ) : ℕ := ⌊nativeArgument h n⌋₊

theorem nativeArgument_expanded h {n} (hn : 1 ≤ n) :
    nativeArgument h n =
      ((n : ℝ) * (1 + h) * log 2 - 2 * log (n : ℝ)) / log coverGrowth := by
  have hq : 0 < dyadicQ n := rpow_pos_of_pos (by norm_num) _
  unfold nativeArgument
  rw [log_div (ne_of_gt (rpow_pos_of_pos hq _)) (pow_ne_zero 2 (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)),
    log_rpow hq, log_pow]
  unfold dyadicQ
  rw [log_rpow (by norm_num : (0 : ℝ) < 2)]
  norm_num
  ring

def nativeGapBudget (h : ℝ) : ℝ :=
  (4 * (1 + h) * log 2 + 2 * log 5) / log coverGrowth

def nativeGap (h : ℝ) : ℕ := ⌈nativeGapBudget h⌉₊ + 1

theorem log_level_gap {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    |log (n : ℝ) - log (m : ℝ)| ≤ log 5 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn5 : (n : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 5 * m)
  have hm5 : (m : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast (by omega : m ≤ 5 * n)
  have h1 := log_le_log hn' hn5
  have h2 := log_le_log hm' hm5
  rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) (ne_of_gt hm')] at h1
  rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) (ne_of_gt hn')] at h2
  rw [abs_le]
  constructor <;> linarith

theorem nativeArgument_gap h (hh : 0 ≤ h) {n m}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    |nativeArgument h n - nativeArgument h m| ≤ nativeGapBudget h := by
  have hA : 0 ≤ log (2 : ℝ) := (log_pos (by norm_num)).le
  have h1h : 0 ≤ 1 + h := by linarith
  have hB : |(n : ℝ) - (m : ℝ)| ≤ 4 := by
    have hn' : (n : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast hnm
    have hm' : (m : ℝ) ≤ (n : ℝ) + 4 := by exact_mod_cast hmn
    rw [abs_le]
    constructor <;> linarith
  have hC := log_level_gap hn hm hnm hmn
  have hD :
      |((n : ℝ) - (m : ℝ)) * (1 + h) * log 2 -
        2 * (log (n : ℝ) - log (m : ℝ))| ≤
      4 * (1 + h) * log 2 + 2 * log 5 := by
    calc
      _ ≤ |((n : ℝ) - (m : ℝ)) * (1 + h) * log 2| +
          |2 * (log (n : ℝ) - log (m : ℝ))| := abs_sub _ _
      _ = |(n : ℝ) - (m : ℝ)| * (1 + h) * log 2 +
          2 * |log (n : ℝ) - log (m : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg h1h,
              abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB h1h) hA)
        (mul_le_mul_of_nonneg_left hC (by norm_num))
  calc
    |nativeArgument h n - nativeArgument h m| =
        |(((n : ℝ) - (m : ℝ)) * (1 + h) * log 2 -
          2 * (log (n : ℝ) - log (m : ℝ))) / log coverGrowth| := by
            rw [nativeArgument_expanded h hn, nativeArgument_expanded h hm]
            congr 1
            ring
    _ = |((n : ℝ) - (m : ℝ)) * (1 + h) * log 2 -
        2 * (log (n : ℝ) - log (m : ℝ))| / log coverGrowth := by
          rw [abs_div, abs_of_pos log_coverGrowth_pos]
    _ ≤ nativeGapBudget h := div_le_div_of_nonneg_right hD log_coverGrowth_pos.le

theorem natFloor_gap_le (u v C : ℝ) (h : u - v ≤ C) :
    ⌊u⌋₊ ≤ ⌊v⌋₊ + (⌈C⌉₊ + 1) := by
  apply Nat.floor_le_of_le
  push_cast
  linarith [Nat.lt_floor_add_one v, Nat.le_ceil C]

/-- The actual adjacent native indices have an explicit uniform gap. -/
theorem nativeIndex_gap h (hh : 0 ≤ h) {n m}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    nativeIndex h n ≤ nativeIndex h m + nativeGap h ∧
      nativeIndex h m ≤ nativeIndex h n + nativeGap h := by
  have hg := abs_le.1 (nativeArgument_gap h hh hn hm hnm hmn)
  constructor
  · exact natFloor_gap_le _ _ _ hg.2
  · exact natFloor_gap_le _ _ _ (by linarith [hg.1])

theorem nat_square_le_two_pow {n} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hA := Nat.mul_le_mul_right n hn
      calc
        (n + 1) ^ 2 ≤ 2 * n ^ 2 := by linarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- `n=4` is already a valid uniform threshold for nonnegative native indices
when `h≥0`; the manuscript subsequently retains still larger bands. -/
theorem nativeArgument_nonneg h (hh : 0 ≤ h) {n} (hn : 4 ≤ n) :
    0 ≤ nativeArgument h n := by
  have hq : (n : ℝ) ^ 2 ≤ dyadicQ n ^ (-1 - h) := by
    unfold dyadicQ
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := (by exact_mod_cast nat_square_le_two_pow hn : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n)
      _ = (2 : ℝ) ^ (n : ℝ) := (rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (-1 - h)) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hA : 1 ≤ dyadicQ n ^ (-1 - h) / (n : ℝ) ^ 2 := by
    apply (le_div_iff₀ (pow_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n) 2)).2
    simpa using hq
  exact div_nonneg (log_nonneg hA) log_coverGrowth_pos.le

end NavierStokes.SlotColoring
