module

public import NavierStokes.MomentRepair
public import NavierStokes.PowerMomentMatrix
public import NavierStokes.SmoothCutoffs
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra

@[expose] public section

/-!
# Constructed smooth moment repairs

The correction profiles are explicit affine rescalings of the constructed
smooth cutoff. Their supports lie strictly inside the supplied positive
intervals. The generalized-power determinant theorem then gives exact
finite-moment repair by an actual compactly supported smooth function.
-/

noncomputable section

open scoped BigOperators ContDiff
open Set Function MeasureTheory

namespace NavierStokes.LocalizedMomentRepair
open scoped BigOperators ContDiff

def innerLower (l u : ℝ) : ℝ := (3 * l + u) / 4
def innerUpper (l u : ℝ) : ℝ := (l + 3 * u) / 4

/-- A concrete smooth bump in the middle half of `(l,u)`. -/
def bump (l u : ℝ) (t : ℝ) : ℝ :=
  SmoothCutoffs.cutoff ((t - (l + u) / 2) / ((u - l) / 4))

theorem bump_contDiff l u : ContDiff ℝ ∞ (bump l u) :=
  SmoothCutoffs.cutoff_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem bump_nonneg l u t : 0 ≤ bump l u t :=
  (SmoothCutoffs.cutoff_mem_Icc _).1

theorem bump_le_one l u t : bump l u t ≤ 1 :=
  (SmoothCutoffs.cutoff_mem_Icc _).2

theorem bump_at_center l u : bump l u ((l + u) / 2) = 1 := by
  apply SmoothCutoffs.cutoff_one_of_abs_le
  simp

theorem bump_support_subset l u (hlu : l < u) :
    support (bump l u) ⊆ Icc (innerLower l u) (innerUpper l u) := by
  intro t ht
  have hs : (t - (l + u) / 2) / ((u - l) / 4) ∈ Ioo (-1 : ℝ) 1 := by simpa [← SmoothCutoffs.cutoff_support]
  have hr : 0 < (u - l) / 4 := by linarith
  have hlo := (lt_div_iff₀ hr).1 hs.1
  have hup := (div_lt_iff₀ hr).1 hs.2
  constructor <;> dsimp [innerLower, innerUpper] <;> linarith

theorem bump_hasCompactSupport l u (hlu : l < u) :
    HasCompactSupport (bump l u) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support_subset l u hlu)

theorem innerInterval_subset_open l u (hlu : l < u) :
    Icc (innerLower l u) (innerUpper l u) ⊆ Ioo l u := by
  intro t ht
  dsimp [innerLower, innerUpper] at ht
  constructor <;> linarith [ht.1, ht.2]

theorem bump_tsupport_subset_open l u (hlu : l < u) :
    tsupport (bump l u) ⊆ Ioo l u := ((closure_minimal (bump_support_subset l u hlu) isClosed_Icc : tsupport (bump l u) ⊆ Icc (innerLower l u) (innerUpper l u))).trans (innerInterval_subset_open l u hlu)

section Family

variable {n : ℕ}

/-- A fixed compact set, independent of the moment debt. -/
def repairRegion (l u : Fin n → ℝ) : Set ℝ :=
  ⋃ j, Icc (innerLower (l j) (u j)) (innerUpper (l j) (u j))

theorem repairRegion_isCompact (l u : Fin n → ℝ) : IsCompact (repairRegion l u) :=
  isCompact_iUnion fun _ => isCompact_Icc

theorem repairRegion_subset_open (l u : Fin n → ℝ) (hlu : ∀ j, l j < u j) :
    repairRegion l u ⊆ ⋃ j, Ioo (l j) (u j) := by
  intro t ht
  obtain ⟨j, hj⟩ := mem_iUnion.1 ht
  exact mem_iUnion.2 ⟨j, innerInterval_subset_open _ _ (hlu j) hj⟩

/-- The actual generalized-power moment matrix of the constructed profiles. -/
def matrix (a l u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  PowerMomentMatrix.bumpMomentMatrix a (fun j => bump (l j) (u j))

theorem matrix_det_ne_zero (a l u : Fin n → ℝ) (ha : Injective a)
    (hl : ∀ j, 0 < l j) (hlu : ∀ j, l j < u j)
    (hsep : ∀ i j, i < j → u i ≤ l j) : (matrix a l u).det ≠ 0 := by
  apply PowerMomentMatrix.bumpMomentMatrix_det_ne_zero a
    (fun j => innerLower (l j) (u j)) (fun j => innerUpper (l j) (u j))
    (fun j => bump (l j) (u j)) ha
  · intro j
    dsimp [innerLower]
    linarith [hl j, hlu j]
  · intro i j hij
    dsimp [innerLower, innerUpper]
    linarith [hlu i, hlu j, hsep i j hij]
  · intro j
    exact (bump_contDiff _ _).continuous
  · exact fun j t => bump_nonneg _ _ t
  · intro j
    exact ⟨(l j + u j) / 2, by rw [bump_at_center]; norm_num⟩
  · exact fun j => bump_support_subset _ _ (hlu j)

/-- Coefficients are computed from the proved nonsingular moment matrix. -/
def coefficients (a l u d : Fin n → ℝ) : Fin n → ℝ := (matrix a l u)⁻¹.mulVec d

/-- The constructed smooth correction for the prescribed finite vector of debts. -/
def repair (a l u d : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, coefficients a l u d j * bump (l j) (u j) t

theorem repair_contDiff (a l u d : Fin n → ℝ) : ContDiff ℝ ∞ (repair a l u d) := by
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (bump_contDiff _ _)

theorem repair_tsupport_subset_open (a l u d : Fin n → ℝ) (hlu : ∀ j, l j < u j) :
    tsupport (repair a l u d) ⊆ ⋃ j, Ioo (l j) (u j) := ((show tsupport (repair a l u d) ⊆ repairRegion l u by
      exact closure_minimal ((show support (repair a l u d) ⊆ repairRegion l u by
          intro t ht
          by_contra hnot
          apply ht
          apply Finset.sum_eq_zero
          intro j _
          rw [(show bump (l j) (u j) t = 0 by
              by_contra hb
              exact hnot (mem_iUnion.2 ⟨j, bump_support_subset _ _ (hlu j) hb⟩)), mul_zero])) (repairRegion_isCompact l u).isClosed)).trans (repairRegion_subset_open l u hlu)

theorem integrable_power_mul_bump (p l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    Integrable (fun t => t ^ p * bump l u t) := by
  apply (integrableOn_iff_integrable_of_support_subset (show support (fun t => t ^ p * bump l u t) ⊆
      Icc (innerLower l u) (innerUpper l u) by
      intro t ht
      apply bump_support_subset l u hlu
      intro hb
      exact ht (by simp [hb]))).1
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ (bump_contDiff l u).continuous.continuousOn
  apply continuousOn_id.rpow_const
  intro t ht
  apply Or.inl
  exact ne_of_gt (lt_of_lt_of_le (show 0 < innerLower l u by dsimp [innerLower]; linarith) ht.1)

/-- The prescribed moments hold as exact ordinary Lebesgue integral identities. -/
theorem repair_exact a l u d (ha : Injective a)
    (hl : ∀ j, 0 < l j) (hlu : ∀ j, l j < u j)
    (hsep : ∀ i j, i < j → u i ≤ l j) (i : Fin n) :
    (∫ t, t ^ a i * repair a l u d t) = d i := by
  rw [(show (fun t => t ^ a i * repair a l u d t) =
      (fun t => ∑ j, coefficients a l u d j * (t ^ a i * bump (l j) (u j) t)) by
      ext t
      simp [repair, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring), integral_finsetSum]
  · simp [integral_const_mul]
    simpa [matrix, PowerMomentMatrix.bumpMomentMatrix, MomentRepair.coefficients,
      coefficients, Matrix.mulVec, dotProduct, mul_comm] using (congrFun (MomentRepair.matrix_mul_coefficients (matrix a l u)
          (matrix_det_ne_zero a l u ha hl hlu hsep) d) i)
  · intro j _
    exact (integrable_power_mul_bump (a i) (l j) (u j) (hl j) (hlu j)).const_mul _

theorem repair_add (a l u d e : Fin n → ℝ) :
    repair a l u (d + e) = repair a l u d + repair a l u e := by
  ext t
  simp [repair, coefficients, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem repair_smul (a l u d : Fin n → ℝ) (r : ℝ) :
    repair a l u (r • d) = r • repair a l u d := by
  ext t
  simp [repair, coefficients, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The fixed-interval, fixed-exponent repair depends linearly on the moment debt. -/
def repairLinearMap (a l u : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := repair a l u
  map_add' := repair_add a l u
  map_smul' r d := repair_smul a l u d r

/-- Decomposition into the finite family of repairs of coordinate debts. -/
theorem repair_eq_sum_coordinate (a l u d : Fin n → ℝ) :
    repair a l u d = fun t => ∑ j, d j * repair a l u (Pi.single j 1) t := by
  have h := congrArg (repairLinearMap a l u) (show (∑ j, d j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) = d by
      ext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply])
  rw [map_sum] at h
  simp [map_smul] at h
  symm
  convert! h using 1
  ext t
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, repairLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]

end Family

section Jets

/-- Iterated differentiation commutes with finite sums of smooth real functions. -/
theorem iteratedDeriv_finite_sum {ι} s (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) k t :
    iteratedDeriv k (∑ i ∈ s, f i ·) t = ∑ i ∈ s, iteratedDeriv k (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      cases k with
      | zero => rfl
      | succ k => rw [SmoothCutoffs.iteratedDeriv_const_succ]
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      change iteratedDeriv k (f i + (∑ j ∈ s, f j ·)) t = _
      rw [iteratedDeriv_add (((hf i).of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt : ContDiffAt ℝ k (f i) t) (((ContDiff.sum (fun j _ => hf j)).of_le
          (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt : ContDiffAt ℝ k (∑ j ∈ s, f j ·) t), ih]

/-- Every derivative of a smooth compactly supported function has a global finite bound. -/
theorem smooth_compact_derivative_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) k :
    ∃ C, 0 ≤ C ∧ ∀ t, |iteratedDeriv k f t| ≤ C := by
  obtain ⟨C, hC⟩ := ((show ∀ j, HasCompactSupport (iteratedDeriv j f) by
      intro j
      induction j with
      | zero => simpa using hc
      | succ j ih =>
          rw [iteratedDeriv_succ]
          exact ih.deriv) k).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  exact (show |iteratedDeriv k f t| ≤ C by simpa [Real.norm_eq_abs] using hC t).trans (le_max_left _ _)

variable {n : ℕ}

end Jets

end NavierStokes.LocalizedMomentRepair
