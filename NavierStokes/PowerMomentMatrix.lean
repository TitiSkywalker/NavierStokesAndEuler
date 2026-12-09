module

public import Init.BinderPredicates
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Stieltjes
open Set

@[expose] public section

/-!
# Generalized-power evaluation matrices

Rolle induction proves uniqueness of an exponential sum at as many ordered
nodes as there are distinct real exponents. Taking logarithms gives the
generalized-power evaluation-matrix part of manuscript Lemma 3.6.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace NavierStokes.PowerMomentMatrix
open scoped BigOperators

/-- A finite exponential sum with arbitrary real exponents. -/
def expSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c j * Real.exp (a j * t)

/-- The evaluation matrix, with exponents indexing rows and nodes indexing columns. -/
def expEvaluationMatrix {n : ℕ} (a x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (a i * x j)

theorem expEvaluationMatrix_det_ne_zero {n} (a x : Fin n → ℝ)
    (ha : Function.Injective a) (hx : StrictMono x) :
    (expEvaluationMatrix a x).det ≠ 0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).1
  apply Matrix.vecMul_injective_iff_isUnit.1
  intro c d hcd
  dsimp at hcd
  have hA : (expEvaluationMatrix a x).vecMul (c - d) = 0 := by
    rw [Matrix.sub_vecMul, hcd, sub_self]
  have hz : ∀ j, expSum a (c - d) (x j) = 0 := by
    intro j
    exact congrFun hA j
  exact sub_eq_zero.1 ((show ∀ (n : ℕ) (a c x : Fin n → ℝ), Function.Injective a → StrictMono x →
        (∀ j, expSum a c (x j) = 0) → c = 0 by
      intro n
      induction n with
      | zero =>
          intro a c x ha hx hz
          ext j
          exact Fin.elim0 j
      | succ n ih =>
          intro a c x ha hx hz
          let a' : Fin n → ℝ := fun j => a j.succ - a 0
          let d : Fin n → ℝ := fun j => c j.succ * (a j.succ - a 0)
          let g : ℝ → ℝ := expSum (a · - a 0) c
          obtain ⟨y, hy, _, hC⟩ := (fun {n : ℕ} (f f' : ℝ → ℝ)
              (hf : ∀ t, HasDerivAt f (f' t) t)
              x (hx : StrictMono x) (hz : ∀ j, f (x j) = 0) ↦ show ∃ y : Fin n → ℝ, StrictMono y ∧
                (∀ j, x j.castSucc < y j ∧ y j < x j.succ) ∧ (∀ j, f' (y j) = 0) by
              choose y hy hA using (show ∀ j : Fin n, ∃ t, t ∈ Ioo (x j.castSucc) (x j.succ) ∧ f' t = 0 by
                  intro j
                  apply exists_hasDerivAt_eq_zero (f := f) (f' := f') (hx j.castSucc_lt_succ)
                  · exact (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).continuousOn
                  · rw [hz, hz]
                  · intro t _
                    exact hf t)
              refine ⟨y, ?_, hy, hA⟩
              intro i j hij
              exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.2 hij)))
                (hy j).1) g (expSum a' d)
            (show ∀ t, HasDerivAt g (expSum a' d t) t by
                intro t
                convert! (fun {n : ℕ} (a c : Fin n → ℝ) t ↦ show HasDerivAt (expSum a c) (expSum a (fun j => c j * a j) t) t by
                    apply HasDerivAt.fun_sum
                    intro j _
                    convert! (((hasDerivAt_id t).const_mul (a j)).exp).const_mul (c j) using 1
                    simp [id_eq]
                    ring) (a · - a 0) c t using 1
                simp [expSum, Fin.sum_univ_succ, a', d]) x hx (show ∀ j, g (x j) = 0 by
                intro j
                dsimp [g]
                rw [(fun {n : ℕ} (a c : Fin n → ℝ) (s t : ℝ) ↦ show expSum (a · - s) c t = expSum a c t * Real.exp (-s * t) by
                    unfold expSum
                    rw [Finset.sum_mul]
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [show (a j - s) * t = a j * t + (-s * t) by ring, Real.exp_add]
                    ring), hz, zero_mul])
          have hB : ∀ j : Fin n, c j.succ = 0 := by
            intro j
            have hj := congrFun (ih a' d y (show Function.Injective a' by
                intro i j hij
                exact Fin.succ_inj.1 (ha (show a i.succ = a j.succ by
                    dsimp [a'] at hij
                    linarith))) hy hC : d = 0) j
            change c j.succ * (a j.succ - a 0) = 0 at hj
            apply (mul_eq_zero.1 hj).resolve_right
            intro heq
            exact Fin.succ_ne_zero j (ha (sub_eq_zero.1 heq))
          ext j
          exact Fin.cases (show c 0 = 0 by
              simpa [expSum, Fin.sum_univ_succ, hB] using (hz 0)) hB j) n a (c - d) x ha hx hz)

/-- Real powers; the row exponents are not restricted to natural numbers. -/
def powerEvaluationMatrix {n : ℕ} (a x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (x j) ^ (a i)

/-- A finite linear combination of arbitrary real powers. -/
def powerSum {n : ℕ} (a c : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, c i * t ^ a i

theorem continuousOn_powerSum {n} (a c : Fin n → ℝ) l u (hl : 0 < l) :
    ContinuousOn (powerSum a c) (Icc l u) := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  apply continuousOn_id.rpow_const
  intro t ht
  exact Or.inl (ne_of_gt (lt_of_lt_of_le hl ht.1))

/-- Columns integrate the real powers over separated intervals against finite
positive measures. Positivity is intrinsic in the type `Measure`. -/
def intervalMomentMatrix {n : ℕ} (a l u : Fin n → ℝ) (μ : Fin n → Measure ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ t in Icc (l j) (u j), t ^ a i ∂μ j

theorem integral_powerSum {n} (a c : Fin n → ℝ) l u
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hl : 0 < l) :
    (∫ t in Icc l u, powerSum a c t ∂μ) =
      ∑ i, c i * ∫ t in Icc l u, t ^ a i ∂μ := by
  unfold powerSum
  rw [integral_finsetSum]
  · simp [integral_const_mul]
  · intro i _
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_const.mul
    apply continuousOn_id.rpow_const
    intro t ht
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hl ht.1))

/-- The manuscript's matrix of ordinary Lebesgue integrals against bump profiles. -/
def bumpMomentMatrix {n : ℕ} (a : Fin n → ℝ) (β : Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ t, t ^ a i * β j t

/--
The ordered bump moment matrix is nonsingular. The bump hypotheses are stated
using explicit separated compact intervals; continuity suffices, so smoothness
is unnecessary. All finite sizes and arbitrary distinct real exponents are
covered. No moment-determinant or inverse estimate is assumed.
-/
theorem bumpMomentMatrix_det_ne_zero {n} (a l u : Fin n → ℝ)
    β (ha : Function.Injective a)
    (hl : ∀ j, 0 < l j) (hsep : ∀ i j, i < j → u i < l j)
    (hcont : ∀ j, Continuous (β j)) (hnonneg : ∀ j t, 0 ≤ β j t)
    (hnonzero : ∀ j, ∃ t, β j t ≠ 0)
    (hsupp : ∀ j, Function.support (β j) ⊆ Icc (l j) (u j)) :
    (bumpMomentMatrix a β).det ≠ 0 := by
  have hC : ∀ j, HasCompactSupport (β j) := fun j =>
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp j)
  have hH : ∀ j t, t ∉ Icc (l j) (u j) → β j t = 0 := by
    intro j t ht
    by_contra h
    exact ht (hsupp j h)
  let μ : Fin n → Measure ℝ := fun j => volume.withDensity (fun t => ENNReal.ofReal (β j t))
  let : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    isFiniteMeasure_withDensity_ofReal ((fun j =>
        (hcont j).integrable_of_hasCompactSupport (hC j) : ∀ j, Integrable (β j)) j).2
  have hD : ∀ j (f : ℝ → ℝ),
      (∫ t in Icc (l j) (u j), f t ∂μ j) =
        ∫ t in Icc (l j) (u j), β j t * f t := by
    intro j f
    dsimp [μ]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hcont j).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun t => ENNReal.ofReal_lt_top) f measurableSet_Icc]
    simp [ENNReal.toReal_ofReal (hnonneg j _), smul_eq_mul]
  have hB : ∀ j, μ j (Icc (l j) (u j)) ≠ 0 := by
    intro j hA
    have heq := hD j (fun _ => (1 : ℝ))
    rw [(Measure.restrict_eq_zero.2 hA : (μ j).restrict (Icc (l j) (u j)) = 0), integral_zero_measure] at heq
    simp [mul_one] at heq
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hH j)] at heq
    obtain ⟨t, ht⟩ := hnonzero j
    have hE : 0 < ∫ t, β j t := (hcont j).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hC j) (hnonneg j) ht
    linarith
  rw [(show bumpMomentMatrix a β = intervalMomentMatrix a l u μ by
      ext i j
      change (∫ t, t ^ a i * β j t) = ∫ t in Icc (l j) (u j), t ^ a i ∂μ j
      rw [hD]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hH j t ht, zero_mul])]
      congr 1
      ext t
      exact mul_comm _ _)]
  exact (fun {n : ℕ} (a l u : Fin n → ℝ)
      μ [∀ j, IsFiniteMeasure (μ j)]
      (ha : Function.Injective a) (hl : ∀ j, 0 < l j)
      (hsep : ∀ i j, i < j → u i < l j)
      (hB : ∀ j, μ j (Icc (l j) (u j)) ≠ 0) ↦ show (intervalMomentMatrix a l u μ).det ≠ 0 by
      apply IsUnit.ne_zero
      apply (Matrix.isUnit_iff_isUnit_det _).1
      apply Matrix.vecMul_injective_iff_isUnit.1
      intro c d hcd
      dsimp at hcd
      have hA : (intervalMomentMatrix a l u μ).vecMul (c - d) = 0 := by
        rw [Matrix.sub_vecMul, hcd, sub_self]
      choose x hx hI using (show ∀ j, ∃ t ∈ Icc (l j) (u j), powerSum a (c - d) t = 0 by
          intro j
          apply (fun μ [IsFiniteMeasure μ] (l u : ℝ) (f : ℝ → ℝ)
            (hB : μ (Icc l u) ≠ 0) (hf : ContinuousOn f (Icc l u))
            (hA : ∫ t in Icc l u, f t ∂μ = 0) ↦ show ∃ t ∈ Icc l u, f t = 0 by
              have hμ : μ.restrict (Icc l u) ≠ 0 := by simpa
              have hG : Integrable f (μ.restrict (Icc l u)) := hf.integrableOn_Icc
              have hF : (μ.restrict (Icc l u)) (Icc l u)ᶜ = 0 := by simp
              obtain ⟨x, hx, hfx⟩ := exists_notMem_null_le_average hμ hG hF
              obtain ⟨y, hy, hfy⟩ := exists_notMem_null_average_le hμ hG hF
              rw [(show ⨍ t in Icc l u, f t ∂μ = 0 by rw [average_eq, hA, smul_zero])] at hfx hfy
              exact isPreconnected_Icc.intermediate_value (show x ∈ Icc l u by simpa using hx) (show y ∈ Icc l u by simpa using hy) hf ⟨hfx, hfy⟩) (μ j) (l j) (u j) _ (hB j)
            (continuousOn_powerSum a (c - d) (l j) (u j) (hl j))
          rw [integral_powerSum a (c - d) (l j) (u j) (μ j) (hl j)]
          exact congrFun hA j)
      exact sub_eq_zero.1 (show c - d = 0 by
          apply Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
                ((fun {n : ℕ} (a x : Fin n → ℝ)
              (ha : Function.Injective a) (hx : StrictMono x) (hE : ∀ j, 0 < x j) ↦ show (powerEvaluationMatrix a x).det ≠ 0 by
                    rw [(show powerEvaluationMatrix a x = expEvaluationMatrix a (fun j => Real.log (x j)) by
                        ext i j
                        simp [powerEvaluationMatrix, expEvaluationMatrix, Real.rpow_def_of_pos (hE j)]
                        rw [mul_comm])]
                    exact expEvaluationMatrix_det_ne_zero a _ ha (show StrictMono (fun j => Real.log (x j)) by
                        intro i j hij
                        exact Real.log_lt_log (hE i) (hx hij))) a x ha (show StrictMono x by
                        intro i j hij
                        exact lt_of_le_of_lt (hx i).2 (lt_of_lt_of_le (hsep i j hij) (hx j).1)) (fun j => lt_of_lt_of_le (hl j) (hx j).1 : ∀ j, 0 < x j))) : IsUnit (powerEvaluationMatrix a x))
          dsimp
          rw [Matrix.zero_vecMul]
          ext j
          exact hI j)) a l u μ ha hl hsep hB

end NavierStokes.PowerMomentMatrix
