module

public import NavierStokes.DiagonalScale
public import NavierStokes.SmoothCutoffs
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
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
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
open Classical

@[expose] public section

/-!
# A constructed compactly supported Taylor–Borel extension

The input is an arbitrary sequence in a real Banach space. We choose increasing
integer cutoff scales and sum actual cutoff monomials. All derivative bounds,
convergence, smoothness, support, and prescribed derivatives at zero are proved.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BorelExtension
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

def monomial (j : ℕ) (v : E) (s : ℝ) : E := (s ^ j / (j.factorial : ℝ)) • v

theorem monomial_contDiff j (v : E) : ContDiff ℝ ∞ (monomial j v) := ((contDiff_id.pow j).div_const _).smul contDiff_const

/-- The actual summand, with no smooth extension supplied as an input. -/
def term (b : ℝ) (j : ℕ) (v : E) (s : ℝ) : E :=
  SmoothCutoffs.cutoff (b * s) • monomial j v s

def template (j : ℕ) (v : E) (s : ℝ) : E :=
  SmoothCutoffs.cutoff s • monomial j v s

theorem term_contDiff b j (v : E) : ContDiff ℝ ∞ (term b j v) :=
  (SmoothCutoffs.scaledCutoff_contDiff b).smul (monomial_contDiff j v)

theorem template_contDiff j (v : E) : ContDiff ℝ ∞ (template j v) :=
  SmoothCutoffs.cutoff_contDiff.smul (monomial_contDiff j v)

theorem template_hasCompactSupport j (v : E) :
    HasCompactSupport (template j v) :=
  SmoothCutoffs.cutoff_hasCompactSupport.smul_right

theorem exists_template_bound j k (v : E) :
    ∃ C, 0 ≤ C ∧ ∀ s, ‖iteratedDeriv k (template j v) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((show HasCompactSupport (iteratedDeriv k (template j v)) by
      induction k with
      | zero => simpa using template_hasCompactSupport j v
      | succ k ih =>
          rw [iteratedDeriv_succ]
          exact ih.deriv)).exists_bound_of_continuous
    ((template_contDiff j v).continuous_iteratedDeriv k (nat_le_infty k))
  exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩

def templateBound (j k : ℕ) (v : E) : ℝ :=
  choose (exists_template_bound j k v)

theorem templateBound_nonneg j k (v : E) : 0 ≤ templateBound j k v :=
  (choose_spec (exists_template_bound j k v)).1

theorem iteratedDeriv_term_zero b j k (v : E) :
    iteratedDeriv k (term b j v) 0 = if k = j then v else 0 := by
  rw [(show term b j v =ᶠ[𝓝 0] monomial j v by
      filter_upwards [SmoothCutoffs.scaledCutoff_eventually_one_at_zero b] with s hs
      change SmoothCutoffs.cutoff (b * s) = 1 at hs
      simp [term, hs, one_smul]).iteratedDeriv_eq, (fun (n j : ℕ) (v : E) ↦ show iteratedDeriv n (monomial j v) 0 = if n = j then v else 0 by
      induction n generalizing j with
      | zero =>
          cases j with
          | zero => simp [monomial]
          | succ j => simp [monomial]
      | succ n ih =>
          cases j with
          | zero =>
              rw [iteratedDeriv_succ']
              rw [(show deriv (monomial 0 v) = fun _ => 0 by
                  rw [(show monomial 0 v = fun _ => v by
                      funext x
                      simp [monomial])]
                  ext x
                  exact deriv_const x v), (fun n ↦ show iteratedDeriv n (fun _ => (0 : E)) = fun _ => 0 by
                  induction n with
                  | zero => rfl
                  | succ n ih =>
                      rw [iteratedDeriv_succ, ih]
                      ext x
                      simp)]
              simp
          | succ j =>
              rw [iteratedDeriv_succ', (fun j v ↦ show deriv (monomial (j + 1) v) = monomial j v by
                  funext s
                  change deriv (fun x => (x ^ (j + 1) / ((j + 1).factorial : ℝ)) • v) s = _
                  rw [((((hasDerivAt_pow (j + 1) s).div_const
                      ((j + 1).factorial : ℝ)).smul_const v).deriv)]
                  unfold monomial
                  congr 1
                  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                  simp [Nat.add_sub_cancel]
                  field_simp), ih]
              simp)]

theorem norm_iteratedDeriv_term_le {b} (hb : 0 < b)
    j k (v : E) s :
    ‖iteratedDeriv k (term b j v) s‖ ≤
      (b ^ k / b ^ j) * templateBound j k v := by
  rw [(fun {b : ℝ} (hb : b ≠ 0) (j k : ℕ) v s ↦ show iteratedDeriv k (term b j v) s =
        (b ^ k / b ^ j) • iteratedDeriv k (template j v) (b * s) by
      rw [(fun {b : ℝ} (hb : b ≠ 0) j v ↦ show term b j v = fun s => (b ^ j)⁻¹ • template j v (b * s) by
          funext s
          simp [term, template, monomial, smul_smul, mul_pow]
          congr 1
          field_simp) hb]
      have ht : ContDiff ℝ (k : WithTop ℕ∞) (template j v) :=
        (template_contDiff j v).of_le (nat_le_infty k)
      have hc : ContDiff ℝ (k : WithTop ℕ∞) (fun x => template j v (b * x)) :=
        ht.comp (contDiff_const.mul contDiff_id)
      change iteratedDeriv k ((b ^ j)⁻¹ • (fun x => template j v (b * x))) s = _
      rw [iteratedDeriv_const_smul hc.contDiffAt, iteratedDeriv_comp_const_smul ht]
      simp [smul_smul]
      congr 1
      ring) (ne_of_gt hb), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ b ^ k / b ^ j)]
  exact mul_le_mul_of_nonneg_left ((fun s ↦ ((choose_spec (exists_template_bound j k v)).2 s : ‖iteratedDeriv k (template j v) s‖ ≤ templateBound j k v)) (b * s))
    (by positivity)

theorem power_ratio_le {b : ℝ} (hb : 1 ≤ b) {k j} (hkj : k < j) :
    b ^ k / b ^ j ≤ 1 / b := by
  have hA : 0 < b := lt_of_lt_of_le zero_lt_one hb
  apply (le_div_iff₀ hA).2
  calc
    (b ^ k / b ^ j) * b = b ^ (k + 1) / b ^ j := by rw [pow_succ]; ring
    _ ≤ 1 := (div_le_one (pow_pos hA j)).2
      (pow_le_pow_right₀ hb (Nat.succ_le_of_lt hkj))

/-- A finite collection of bounds controls every derivative below the degree. -/
def boundSum (j : ℕ) (v : E) : ℝ :=
  ∑ k ∈ Finset.range j, templateBound j k v

theorem templateBound_le_boundSum {j k} (hkj : k < j) (v : E) :
    templateBound j k v ≤ boundSum j v := Finset.single_le_sum (fun i _ => templateBound_nonneg j i v)
    (Finset.mem_range.2 hkj)

def localScale (a : ℕ → E) (j : ℕ) : ℕ :=
  choose (exists_nat_gt ((2 : ℝ) ^ j * boundSum j (a j)))

theorem localScale_bound (a : ℕ → E) j :
    (2 : ℝ) ^ j * boundSum j (a j) < localScale a j :=
  choose_spec (exists_nat_gt ((2 : ℝ) ^ j * boundSum j (a j)))

/-- Increasing positive integer scales; they are selected from proved finite bounds. -/
def scale (a : ℕ → E) : ℕ → ℕ := DiagonalScale.doublingEnvelope (localScale a)

theorem scale_pos (a : ℕ → E) j : 0 < scale a j :=
  DiagonalScale.doublingEnvelope_pos (localScale a) j

theorem scale_ge_one (a : ℕ → E) j : (1 : ℝ) ≤ scale a j := by
  exact_mod_cast scale_pos a j

theorem boundSum_le_scale (a : ℕ → E) j :
    boundSum j (a j) ≤ (1 / 2 : ℝ) ^ j * scale a j := by
  calc
    boundSum j (a j) = (1 / 2 : ℝ) ^ j * ((2 : ℝ) ^ j * boundSum j (a j)) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ (1 / 2 : ℝ) ^ j * scale a j :=
      mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ j * boundSum j (a j) ≤ scale a j by
          exact (localScale_bound a j).le.trans
            (by exact_mod_cast DiagonalScale.doublingEnvelope_ge (localScale a) j)) (by positivity)

/-- The finitely many early terms retain their actual derivative bounds. -/
def majorant (a : ℕ → E) (k j : ℕ) : ℝ :=
  if k < j then (1 / 2 : ℝ) ^ j
  else (((scale a j : ℝ) ^ k) / (scale a j : ℝ) ^ j) * templateBound j k (a j)

theorem majorant_summable (a : ℕ → E) k : Summable (majorant a k) := by
  apply summable_geometric_two.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with j hj
  simp [majorant, ite_eq_left hj]

theorem norm_iteratedDeriv_term_le_majorant (a : ℕ → E) k j s :
    ‖iteratedDeriv k (term (scale a j) j (a j)) s‖ ≤ majorant a k j := by
  unfold majorant
  split_ifs with hkj
  · exact (fun a {j k : ℕ} (hkj : k < j) s ↦ show ‖iteratedDeriv k (term (scale a j) j (a j)) s‖ ≤ (1 / 2 : ℝ) ^ j by
      have hb : (1 : ℝ) ≤ scale a j := scale_ge_one a j
      calc
        _ ≤ (((scale a j : ℝ) ^ k) / (scale a j : ℝ) ^ j) * templateBound j k (a j) :=
          norm_iteratedDeriv_term_le (lt_of_lt_of_le zero_lt_one hb : (0 : ℝ) < scale a j) j k (a j) s
        _ ≤ (1 / (scale a j : ℝ)) * boundSum j (a j) :=
          mul_le_mul (power_ratio_le hb hkj) (templateBound_le_boundSum hkj (a j))
            (templateBound_nonneg j k (a j)) (by positivity)
        _ ≤ (1 / (scale a j : ℝ)) * ((1 / 2 : ℝ) ^ j * scale a j) :=
          mul_le_mul_of_nonneg_left (boundSum_le_scale a j) (by positivity)
        _ = (1 / 2 : ℝ) ^ j := by field_simp) a hkj s
  · simp [norm_iteratedDeriv_term_le, scale_pos]

section Complete

variable [CompleteSpace E]

/-- An actual series of compactly supported cutoff monomials. -/
def extension (a : ℕ → E) (s : ℝ) : E :=
  ∑' j, term (scale a j) j (a j) s

theorem extension_contDiff (a : ℕ → E) : ContDiff ℝ ∞ (extension a) := by
  apply contDiff_tsum (N := ⊤) (v := majorant a)
    (fun j => term_contDiff (scale a j) j (a j))
    (fun k _ => majorant_summable a k)
  intro k j s _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedDeriv_term_le_majorant a k j s

theorem iteratedDeriv_extension (a : ℕ → E) k s :
    iteratedDeriv k (extension a) s =
      ∑' j, iteratedDeriv k (term (scale a j) j (a j)) s := by
  simp [iteratedDeriv_eq_equiv_comp]
  change (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm
      (iteratedFDeriv ℝ k (∑' j : ℕ, term (scale a j) j (a j) ·) s) = _
  rw [(iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := ⊤) (v := majorant a)
      (fun j => term_contDiff (scale a j) j (a j))
      (fun n _ => majorant_summable a n)
      (fun n j x _ => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact norm_iteratedDeriv_term_le_majorant a n j x)
      (k := k) le_top s)]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toContinuousLinearEquiv.map_tsum

/-- Every prescribed jet is attained, including the zeroth jet. -/
theorem extension_jets (a : ℕ → E) k :
    iteratedDeriv k (extension a) 0 = a k := by simp [iteratedDeriv_extension, iteratedDeriv_term_zero, tsum_eq_single k, tsum_eq_single]

end Complete

end NavierStokes.BorelExtension
