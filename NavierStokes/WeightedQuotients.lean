module

public import NavierStokes.FlatZeroExtension
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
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
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import NavierStokes.FlatCutoff
open Real

@[expose] public section

/-!
# Square roots and signed quotients from weighted derivative bounds

The estimates use genuine Fréchet derivatives. A normalization used in a
pointwise estimate is constant in the differentiation variable: no regularity
of the quotient by a variable flat weight is assumed.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WeightedQuotients
open scoped Topology ContDiff BigOperators

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

noncomputable def rpowCoeff (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpowCoeff p n * (p - (n : ℝ))

/-- Actual scalar derivatives of a real power on the positive half-line. -/
theorem iteratedDeriv_rpow p n {t} (ht : 0 < t) :
    iteratedDeriv n (fun t => t ^ p) t = rpowCoeff p n * t ^ (p - (n : ℝ)) := by
  induction n generalizing t with
  | zero => simp [rpowCoeff]
  | succ n ih =>
      rw [iteratedDeriv_succ, (((hasDerivAt_rpow_const (p := p - (n : ℝ))
          (Or.inl ht.ne')).const_mul (rpowCoeff p n)).congr_of_eventuallyEq (show iteratedDeriv n (fun t => t ^ p) =ᶠ[𝓝 t]
          (rpowCoeff p n * · ^ (p - (n : ℝ))) by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
          exact ih hx)).deriv]
      simp [rpowCoeff, Nat.cast_add, Nat.cast_one]
      rw [show p - (n : ℝ) - 1 = p - ((n : ℝ) + 1) by ring]
      ring

def coeffBound (p : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), |rpowCoeff p k|) + 1

theorem coeffBound_nonneg p n : 0 ≤ coeffBound p n := by
  unfold coeffBound
  positivity

theorem rpow_jet_bound p {B t} (hB : 1 ≤ B) (ht : 0 < t)
    (hp : t ^ p ≤ B) (hi : t⁻¹ ≤ B) {i n} (hin : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun t => t ^ p) t‖ ≤ coeffBound p n * B ^ (n + 1) := by
  have hA : 0 ≤ t ^ p := (rpow_pos_of_pos ht p).le
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_rpow p i ht,
    norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos ht _)]
  calc
    _ ≤ coeffBound p n * (B * B ^ i) :=
      mul_le_mul ((fun {i n : ℕ} hi ↦ show |rpowCoeff p i| ≤ coeffBound p n by
          exact (Finset.single_le_sum (f := fun k => |rpowCoeff p k|) (fun k _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi) : i ∈ Finset.range (n + 1)) : |rpowCoeff p i| ≤ ∑ k ∈ Finset.range (n + 1), |rpowCoeff p k|).trans (le_add_of_nonneg_right zero_le_one)) hin) (show t ^ (p - (i : ℝ)) ≤ B * B ^ i by
              rw [rpow_sub ht, rpow_natCast, div_eq_mul_inv, ← inv_pow]
              exact mul_le_mul hp (show (t⁻¹) ^ i ≤ B ^ i by gcongr) (pow_nonneg (inv_nonneg.2 ht.le) _) (zero_le_one.trans hB : 0 ≤ B)) (rpow_pos_of_pos ht _).le
        (coeffBound_nonneg p n)
    _ = coeffBound p n * B ^ (i + 1) := by rw [pow_succ]; ring
    _ ≤ coeffBound p n * B ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.add_le_add_right hin 1))
        (coeffBound_nonneg p n)

theorem sqrt_le_of_bounds {B t} (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : t ≤ B) :
    sqrt t ≤ B := by
  have hs := sq_sqrt ht
  have hsn := sqrt_nonneg t
  nlinarith

theorem neg_half_power_bound {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hi : t⁻¹ ≤ B) :
    t ^ (-(1 / 2 : ℝ)) ≤ B := by
  rw [rpow_neg ht.le, ← inv_rpow ht.le, ← sqrt_eq_rpow]
  exact sqrt_le_of_bounds hB (inv_nonneg.2 ht.le) hi

section Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rpow_comp_jet_bound {f} {s} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hfpos : ∀ x ∈ s, 0 < f x)
    {x : E} (hx : x ∈ s) p n {B} (hB : 1 ≤ B)
    (hp : f x ^ p ≤ B) (hi : (f x)⁻¹ ≤ B)
    (hjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (f · ^ p) x‖ ≤
      n.factorial * coeffBound p n * B ^ (2 * n + 1) := by
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ p) (Ioi 0) := by
    intro t ht
    exact (contDiffAt_rpow_const_of_ne (show 0 < t from ht).ne').contDiffWithinAt
  convert! ((fun {f : E → ℝ} {g : ℝ → ℝ} {s : Set E} {t : Set ℝ}
        (hs : IsOpen s) (ht : IsOpen t) (hf : ContDiffOn ℝ ∞ f s)
        (hg : ContDiffOn ℝ ∞ g t) (hA : MapsTo f s t) {x : E} (hx : x ∈ s)
        n {C D : ℝ}
        (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
        (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) ↦ show ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n.factorial * C * D ^ n by
        simpa [iteratedFDerivWithin_of_isOpen n hs hx] using (norm_iteratedFDerivWithin_comp_le hg hf (nat_le_infty n)
            ht.uniqueDiffOn hs.uniqueDiffOn hA hx
            (by
              intro i hi
              rw [iteratedFDerivWithin_of_isOpen i ht (hA hx)]
              exact hC i hi)
            (by
              intro i hi hin
              rw [iteratedFDerivWithin_of_isOpen i hs hx]
              exact hD i hi hin))) hs isOpen_Ioi hf hg hfpos hx n
      (fun i hin => rpow_jet_bound p hB (hfpos x hx) hp hi hin)
      (by
        intro i h1 hin
        exact (hjet i h1 hin).trans (by
          simpa [pow_one] using pow_le_pow_right₀ hB h1))) using 1
  rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]
  ring

theorem norm_jet_const_mul {f} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    c n :
    ‖iteratedFDeriv ℝ n (c * f ·) x‖ = |c| * ‖iteratedFDeriv ℝ n f x‖ := by
  rw [(show iteratedFDeriv ℝ n (c * f ·) x = c • iteratedFDeriv ℝ n f x by
      simpa [smul_eq_mul] using
        iteratedFDeriv_const_smul_apply' (a := c) (hf.of_le (nat_le_infty n)))]
  exact norm_smul c (iteratedFDeriv ℝ n f x)

/-- The multiplier here is a fixed scalar at the point being estimated. -/
def normalizeAt (w : ℝ) (f : E → ℝ) : E → ℝ := fun y => w⁻¹ * f y

theorem normalized_jet_bound {g} {s} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) {x : E} (hx : x ∈ s) {w B} (hw : 0 < w)
    n (hjet : ‖iteratedFDeriv ℝ n g x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ n (normalizeAt w g) x‖ ≤ B := by
  change ‖iteratedFDeriv ℝ n (w⁻¹ * g ·) x‖ ≤ B
  rw [norm_jet_const_mul (hg.contDiffAt (hs.mem_nhds hx)),
    abs_of_pos (inv_pos.2 hw)]
  simpa [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using (mul_le_mul_of_nonneg_left hjet (inv_pos.2 hw).le)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalized_pos {g} {s : Set E} {w} (hw : 0 < w)
    (hg : ∀ x ∈ s, 0 < g x) {x} (hx : x ∈ s) : 0 < normalizeAt w g x :=
  mul_pos (inv_pos.2 hw) (hg x hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalized_bounds {g} {s : Set E} {w B} (hw : 0 < w) (hB : 1 ≤ B)
    (hg : ∀ x ∈ s, 0 < g x) {x} (hx : x ∈ s)
    (hlo : w / B ≤ g x) (hhi : g x ≤ w * B) :
    normalizeAt w g x ≤ B ∧ (normalizeAt w g x)⁻¹ ≤ B := by
  constructor
  · have h := mul_le_mul_of_nonneg_left hhi (inv_pos.2 hw).le
    simpa [normalizeAt, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using h
  · apply (inv_le_iff_one_le_mul₀ (normalized_pos hw hg hx)).2
    simpa [normalizeAt, mul_comm, inv_mul_cancel₀ hw.ne', mul_inv_cancel₀ hw.ne',
      mul_assoc, one_mul] using (mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans_le hB : 0 < B)).1 hlo) (inv_pos.2 hw).le)

theorem normalized_contDiffOn {g} {s : Set E} (hg : ContDiffOn ℝ ∞ g s) w :
    ContDiffOn ℝ ∞ (normalizeAt w g) s := contDiffOn_const.mul hg

theorem jet_congr {f g : E → ℝ} {x} (h : f =ᶠ[𝓝 x] g) n :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  simp [← iteratedFDerivWithin_univ]
  exact (h.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h.eq_of_nhds n

omit [NormedSpace ℝ E] in
/-- Actual powers separate from a fixed positive rescaling on the given open domain. -/
theorem rpow_rescale_eventually {g} {s} (hs : IsOpen s)
    (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) {w} (hw : 0 < w) (p : ℝ) :
    (g · ^ p) =ᶠ[𝓝 x] (fun y => w ^ p * (normalizeAt w g y) ^ p) := by
  filter_upwards [hs.mem_nhds hx] with y hy
  rw [← mul_rpow hw.le (normalized_pos hw hpos hy).le]
  congr 1
  simp [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

/-- Square-root estimates retain exactly the square root of the small weight. -/
theorem sqrt_jet_bound {g} {s} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
    {w B} (hw : 0 < w) (hB : 1 ≤ B) n
    (hlo : w / B ≤ g x) (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ n (fun y => sqrt (g y)) x‖ ≤
      sqrt w * (n.factorial * coeffBound (1 / 2) n) * B ^ (2 * n + 1) := by
  obtain ⟨hu, hi⟩ := normalized_bounds hw hB hpos hx hlo (show g x ≤ w * B by
      simpa only [norm_iteratedFDeriv_zero, norm_eq_abs, abs_of_pos (hpos x hx)] using (hjet 0 (Nat.zero_le n)))
  simpa only [← sqrt_eq_rpow] using ((fun {g : E → ℝ} {s : Set E} (hs : IsOpen s)
        (hg : ContDiffOn ℝ ∞ g s) (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
        {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B) p n
        (hC : (normalizeAt w g x) ^ p ≤ B) (hA : (normalizeAt w g x)⁻¹ ≤ B)
        (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B) ↦ show ‖iteratedFDeriv ℝ n (g · ^ p) x‖ ≤
          w ^ p * (n.factorial * coeffBound p n) * B ^ (2 * n + 1) by
        have hf := normalized_contDiffOn hg w
        have hfp : ∀ y ∈ s, 0 < normalizeAt w g y := fun y hy => normalized_pos hw hpos hy
        rw [(jet_congr (rpow_rescale_eventually hs hpos hx hw p) n), norm_jet_const_mul ((hf.contDiffAt (hs.mem_nhds hx)).rpow_const_of_ne
          (hfp x hx).ne'), abs_of_pos (rpow_pos_of_pos hw p)]
        exact (mul_le_mul_of_nonneg_left (rpow_comp_jet_bound hs hf hfp hx p n hB hC hA
            (fun i _ hin => normalized_jet_bound hs hg hx hw i (hjet i hin))) (rpow_pos_of_pos hw p).le).trans_eq (by ring)) hs hg hpos hx hw hB (1 / 2) n
      ((fun {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hu : t ≤ B) ↦ show t ^ (1 / 2 : ℝ) ≤ B by
          rw [← sqrt_eq_rpow]
          exact sqrt_le_of_bounds hB ht.le hu) hB (normalized_pos hw hpos hx) hu) hi hjet)

def orderBound (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * coeffBound p k

theorem orderBound_nonneg p n : 0 ≤ orderBound p n := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k)

theorem orderBound_le p {i n} (hi : i ≤ n) :
    i.factorial * coeffBound p i ≤ orderBound p n := Finset.single_le_sum (f := fun k => (k.factorial : ℝ) * coeffBound p k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

theorem rpow_comp_jets_bound {f} {s} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hfpos : ∀ x ∈ s, 0 < f x)
    {x : E} (hx : x ∈ s) p n {B} (hB : 1 ≤ B)
    (hp : f x ^ p ≤ B) (hi : (f x)⁻¹ ≤ B)
    (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ B) {i} (hin : i ≤ n) :
    ‖iteratedFDeriv ℝ i (f · ^ p) x‖ ≤ orderBound p n * B ^ (2 * n + 1) := by
  apply (rpow_comp_jet_bound hs hf hfpos hx p i hB hp hi
      (fun k _ hk => hjet k (hk.trans hin))).trans
  exact mul_le_mul (orderBound_le p hin)
    (pow_le_pow_right₀ hB (by omega)) (pow_nonneg (zero_le_one.trans hB) _)
    (orderBound_nonneg p n)

def chooseSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)

omit [NormedSpace ℝ E] in
theorem signed_rescale_eventually {g r} {s} (hs : IsOpen s)
    (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) {w} (hw : 0 < w) :
    (fun y => r y / (2 * sqrt (g y))) =ᶠ[𝓝 x]
      (fun y => (sqrt w / 2) *
        (normalizeAt w r y * (normalizeAt w g y) ^ (-(1 / 2 : ℝ)))) := by
  filter_upwards [hs.mem_nhds hx] with y hy
  have hG := normalized_pos hw hpos hy
  rw [rpow_neg hG.le, ← sqrt_eq_rpow]
  calc
    _ = (sqrt w) ^ 2 * normalizeAt w r y /
        (2 * (sqrt w * sqrt (normalizeAt w g y))) := by rw [(sq_sqrt hw.le), ← (show r y = w * normalizeAt w r y by simp [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]), ← (show sqrt (g y) = sqrt w * sqrt (normalizeAt w g y) by
            rw [← sqrt_mul hw.le]
            congr 1
            simp [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul])]
    _ = _ := by
      field_simp [(sqrt_pos.2 hw).ne', (sqrt_pos.2 hG).ne']

end Frechet

section PolynomialControl

variable {X : Type*}

variable {s : Set X} {S T f g : X → ℝ}

end PolynomialControl

section WeightedJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end WeightedJets

section GaussianEdge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end GaussianEdge

end NavierStokes.WeightedQuotients
