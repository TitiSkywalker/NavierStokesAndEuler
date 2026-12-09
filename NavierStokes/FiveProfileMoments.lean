module

public import NavierStokes.JetBounds
public import NavierStokes.FiveRowRank
public import NavierStokes.UniformAngularReset
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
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
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast
public import Std.Data.DTreeMap.Internal.Balancing
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
open Real

@[expose] public section

/-!
# Five actual profile moments on a reserved positive patch

Two axial bumps and three angular bumps are supported in disjoint halves of
the patch. Positive amplitude factoring removes the background parameters
from the normalized quadratic system.
-/

noncomputable section


open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.FiveProfileMoments
open scoped BigOperators ContDiff Topology

structure Patch where
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  ordered : left < right

noncomputable def Patch.mid (P : Patch) : ℝ := (P.left + P.right) / 2

noncomputable def Patch.leftHalf (P : Patch) : Patch :=
  ⟨P.left, P.mid, P.left_pos, by dsimp [mid]; linarith [P.ordered]⟩

noncomputable def Patch.rightHalf (P : Patch) : Patch :=
  ⟨P.mid, P.right, by dsimp [mid]; linarith [P.left_pos, P.ordered],
    by dsimp [mid]; linarith [P.ordered]⟩

section Family

variable {n : ℕ}

noncomputable def lower (P : Patch) (j : Fin n) : ℝ := FiveRowRank.cellLower P.left P.right j
noncomputable def upper (P : Patch) (j : Fin n) : ℝ := FiveRowRank.cellUpper P.left P.right j
noncomputable def bump (P : Patch) (j : Fin n) : ℝ → ℝ :=
  LocalizedMomentRepair.bump (lower P j) (upper P j)

theorem lower_gt_left P (j : Fin n) : P.left < lower P j :=
  FiveRowRank.cellLower_gt _ _ P.ordered j

theorem lower_lt_upper P (j : Fin n) : lower P j < upper P j :=
  FiveRowRank.cell_lower_lt_upper _ _ P.ordered j

theorem upper_lt_right P (j : Fin n) : upper P j < P.right :=
  FiveRowRank.cellUpper_lt _ _ P.ordered j

theorem intervals_separated P (i j : Fin n) (hij : i < j) : upper P i ≤ lower P j :=
  FiveRowRank.cell_separated _ _ P.ordered i j hij

theorem bump_contDiff P (j : Fin n) : ContDiff ℝ ∞ (bump P j) :=
  LocalizedMomentRepair.bump_contDiff _ _

theorem bump_tsupport P (j : Fin n) :
    tsupport (bump P j) ⊆ Ioo (lower P j) (upper P j) :=
  LocalizedMomentRepair.bump_tsupport_subset_open _ _ (lower_lt_upper P j)

theorem bump_support_patch P (j : Fin n) : support (bump P j) ⊆ Icc P.left P.right := by grind [bump_tsupport, subset_tsupport, lower_gt_left, upper_lt_right]

theorem bumps_disjoint P (i j : Fin n) (hij : i ≠ j) x :
    bump P i x * bump P j x = 0 := by
  by_cases hi : bump P i x = 0
  · simp [hi]
  by_cases hj : bump P j x = 0
  · simp [hj]
  have hix := bump_tsupport P i (subset_tsupport _ hi)
  have hjx := bump_tsupport P j (subset_tsupport _ hj)
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [intervals_separated P i j h, hix.2, hjx.1]
  · linarith [intervals_separated P j i h, hjx.2, hix.1]

noncomputable def correction (P : Patch) (c : Fin n → ℝ) (x : ℝ) : ℝ := ∑ j, c j * bump P j x

theorem correction_contDiff P (c : Fin n → ℝ) : ContDiff ℝ ∞ (correction P c) :=
  ContDiff.sum (fun j _ => contDiff_const.mul (bump_contDiff P j))

theorem correction_support P (c : Fin n → ℝ) :
    support (correction P c) ⊆ Icc P.left P.right := by
  intro x hx
  by_contra hA
  apply hx
  apply Finset.sum_eq_zero
  intro j _
  have hb : bump P j x = 0 := by
    by_contra hn
    exact hA (bump_support_patch P j hn)
  simp [hb]

theorem correction_tsupport P (c : Fin n → ℝ) :
    tsupport (correction P c) ⊆ Ioo P.left P.right := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (LocalizedMomentRepair.repairRegion_subset_open (lower (n := n) P) (upper P) (lower_lt_upper P) ((closure_minimal (show support (correction P c) ⊆ LocalizedMomentRepair.repairRegion (lower (n := n) P) (upper P) by
      intro x hx
      by_contra hA
      apply hx
      apply Finset.sum_eq_zero
      intro j _
      simp [(show bump P j x = 0 by
          by_contra hn
          exact hA (mem_iUnion.2 ⟨j,
            LocalizedMomentRepair.bump_support_subset _ _ (lower_lt_upper P j) hn⟩))]) (LocalizedMomentRepair.repairRegion_isCompact (lower (n := n) P) (upper P)).isClosed) hx))
  exact ⟨(lower_gt_left P j).trans hj.1, hj.2.trans (upper_lt_right P j)⟩

theorem weighted_integrable (P : Patch) (s : ℝ) g
    (hg : Continuous g) (hs : support g ⊆ Icc P.left P.right) :
    Integrable (fun x => x ^ s * g x) := by
  have hA : support (fun x => x ^ s * g x) ⊆ Icc P.left P.right := by simp; grind
  apply (integrableOn_iff_integrable_of_support_subset hA).1
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ hg.continuousOn
  apply continuousOn_id.rpow_const
  intro x hx
  exact Or.inl (ne_of_gt (P.left_pos.trans_le hx.1))

theorem correction_square P (c : Fin n → ℝ) x :
    (correction P c x) ^ 2 = ∑ j, (c j) ^ 2 * (bump P j x) ^ 2 := by
  change (∑ j, c j * bump P j x) ^ 2 = _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    calc
      _ = (c i * c j) * (bump P i x * bump P j x) := by ring
      _ = 0 := by rw [bumps_disjoint P i j hji.symm x, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

noncomputable def bumpMoment (P : Patch) (s : ℝ) (j : Fin n) : ℝ := ∫ x, x ^ s * bump P j x
noncomputable def squareMoment (P : Patch) (s : ℝ) (j : Fin n) : ℝ := ∫ x, x ^ s * (bump P j x) ^ 2

theorem weighted_correction_integrable P (s : ℝ) (c : Fin n → ℝ) :
    Integrable (fun x => x ^ s * correction P c x) :=
  weighted_integrable P s _ (correction_contDiff P c).continuous (correction_support P c)

theorem weighted_square_integrable P (s : ℝ) (c : Fin n → ℝ) :
    Integrable (fun x => x ^ s * (correction P c x) ^ 2) := by
  apply weighted_integrable P s _ ((correction_contDiff P c).continuous.pow 2)
  intro x hx
  apply correction_support P c
  intro hz
  exact hx (by simp [hz])

theorem correction_moment P s (c : Fin n → ℝ) :
    (∫ x, x ^ s * correction P c x) = ∑ j, c j * bumpMoment P s j := by
  rw [(show (fun x => x ^ s * correction P c x) =
      fun x => ∑ j, c j * (x ^ s * bump P j x) by
      funext x
      simp [correction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring), integral_finsetSum]
  · simp [integral_const_mul, bumpMoment]
  · intro j _
    exact (weighted_integrable P s _ (bump_contDiff P j).continuous (bump_support_patch P j)).const_mul _

theorem correction_square_moment P s (c : Fin n → ℝ) :
    (∫ x, x ^ s * (correction P c x) ^ 2) = ∑ j, (c j) ^ 2 * squareMoment P s j := by
  rw [(show (fun x => x ^ s * (correction P c x) ^ 2) =
      fun x => ∑ j, (c j) ^ 2 * (x ^ s * (bump P j x) ^ 2) by
      funext x
      rw [correction_square, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring), integral_finsetSum]
  · simp [integral_const_mul, squareMoment]
  · intro j _
    apply Integrable.const_mul
    apply weighted_integrable P s _ ((bump_contDiff P j).continuous.pow 2)
    intro x hx
    apply bump_support_patch P j
    intro hz
    exact hx (by simp [hz])

noncomputable def momentMatrix (P : Patch) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LocalizedMomentRepair.matrix a (lower P) (upper P)

theorem momentMatrix_det_ne_zero P (a : Fin n → ℝ) (ha : Injective a) :
    (momentMatrix P a).det ≠ 0 :=
  LocalizedMomentRepair.matrix_det_ne_zero a _ _ ha
    (fun j => P.left_pos.trans (lower_gt_left P j)) (lower_lt_upper P) (intervals_separated P)

noncomputable def matrixEquiv (P : Patch) (a : Fin n → ℝ) (ha : Injective a) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (momentMatrix P a).mulVec
      invFun := (momentMatrix P a)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c => Matrix.mulVec_smul _ r c
      left_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.2 (momentMatrix_det_ne_zero P a ha)), Matrix.one_mulVec]
      right_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.2 (momentMatrix_det_ne_zero P a ha)), Matrix.one_mulVec] }

theorem matrixEquiv_apply P a ha c (i : Fin n) :
    matrixEquiv P a ha c i = ∫ x, x ^ a i * correction P c x := by
  rw [correction_moment]
  change ∑ j, (momentMatrix P a) i j * c j = _
  apply Finset.sum_congr rfl
  intro j _
  change bumpMoment P (a i) j * c j = _
  ring

theorem correction_iteratedDeriv P (c : Fin n → ℝ) k x :
    iteratedDeriv k (correction P c) x = ∑ j, c j * iteratedDeriv k (bump P j) x := by
  change iteratedDeriv k (∑ j, c j * bump P j ·) x = _
  rw [LocalizedMomentRepair.iteratedDeriv_finite_sum Finset.univ
    (fun j x => c j * bump P j x) (fun j => contDiff_const.mul (bump_contDiff P j)) k x]
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedDeriv_const_mul (c j) ((bump_contDiff P j).of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt

theorem correction_derivative_bound P k :
    ∃ C, 0 ≤ C ∧ ∀ (c : Fin n → ℝ) (x : ℝ), |iteratedDeriv k (correction P c) x| ≤ C * ‖c‖ := by
  choose C hC hA using (fun j =>
      LocalizedMomentRepair.smooth_compact_derivative_bound _ (bump_contDiff P j)
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support_patch P j)) k : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x, |iteratedDeriv k (bump P j) x| ≤ C)
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun c x => ?_⟩
  rw [correction_iteratedDeriv]
  calc
    _ ≤ ∑ j, |c j * iteratedDeriv k (bump P j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖c‖ * C j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hA j x) (abs_nonneg _) (norm_nonneg _)
      simpa [norm_eq_abs] using norm_le_pi_norm c j
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

end Family

abbrev Coeff := (Fin 2 → ℝ) × (Fin 3 → ℝ)
abbrev Debt := Fin 5 → ℝ

def GoodExponent (b : ℝ) : Prop := b ≠ -1 / 2 ∧ b ≠ 1 / 2 ∧ b ≠ 3 / 2

theorem good_initial : GoodExponent (1 / 10 : ℝ) := by norm_num [GoodExponent]

theorem good_outgoing lam (hlam : 0 < lam) : GoodExponent (-1 / 2 - lam) := by
  unfold GoodExponent
  constructor
  · linarith
  · constructor <;> linarith

noncomputable def axialPowers (b : ℝ) : Fin 2 → ℝ := ![0, b + 1 / 2]
noncomputable def angularPowers (b : ℝ) : Fin 3 → ℝ := ![1 / 2, b, b - 1]

theorem axialPowers_injective b (hb : GoodExponent b) : Injective (axialPowers b) := by
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> norm_num [axialPowers] at hij <;> norm_num at hne
  all_goals exact hb.1 (by linarith)

theorem angularPowers_injective b (hb : GoodExponent b) : Injective (angularPowers b) := by
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;> norm_num [angularPowers] at hij <;> norm_num at hne
  all_goals first | exact hb.2.1 (by linarith) | exact hb.2.2 (by linarith)

noncomputable def u (P : Patch) (c : Coeff) : ℝ → ℝ := correction P.leftHalf c.1
noncomputable def e (P : Patch) (c : Coeff) : ℝ → ℝ := correction P.rightHalf c.2

noncomputable def linearEquiv (P : Patch) (b : ℝ) (hb : GoodExponent b) : Coeff ≃L[ℝ] Coeff :=
  (matrixEquiv P.leftHalf (axialPowers b) (axialPowers_injective b hb)).prodCongr
    (matrixEquiv P.rightHalf (angularPowers b) (angularPowers_injective b hb))

noncomputable def quadraticBilin (P : Patch) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff where
  toFun c :=
    { toFun := fun d =>
        (0, ![0,
          (1 / 2) * ∑ j, squareMoment P.rightHalf 0 j * c.2 j * d.2 j -
            ∑ i, squareMoment P.leftHalf 0 i * c.1 i * d.1 i,
          (1 / 2) * ∑ j, squareMoment P.rightHalf (-1) j * c.2 j * d.2 j])
      map_add' := fun d f => by
        apply Prod.ext
        · ext i; simp
        · ext i; fin_cases i <;> simp [Pi.add_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
      map_smul' := fun r d => by
        apply Prod.ext
        · ext i; simp
        · ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring }
  map_add' c d := by
    apply LinearMap.ext
    intro f
    apply Prod.ext
    · ext i; simp
    · ext i; fin_cases i <;> simp [Pi.add_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  map_smul' r c := by
    apply LinearMap.ext
    intro f
    apply Prod.ext
    · ext i; simp
    · ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

noncomputable def quadraticCLM (P : Patch) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp (quadraticBilin P))

noncomputable def normalizedMap (P : Patch) (b : ℝ) (c : Coeff) : Coeff :=
  (![∫ x, u P c x, ∫ x, x ^ (b + 1 / 2) * u P c x],
    ![∫ x, x ^ (1 / 2 : ℝ) * e P c x,
      (∫ x, x ^ b * e P c x) + (1 / 2) * (∫ x, (e P c x) ^ 2) - ∫ x, (u P c x) ^ 2,
      (∫ x, x ^ (b - 1) * e P c x) + (1 / 2) * (∫ x, x ^ (-1 : ℝ) * (e P c x) ^ 2)])

theorem linearEquiv_apply P b hb c :
    linearEquiv P b hb c =
      (![∫ x, u P c x, ∫ x, x ^ (b + 1 / 2) * u P c x],
        ![∫ x, x ^ (1 / 2 : ℝ) * e P c x, ∫ x, x ^ b * e P c x, ∫ x, x ^ (b - 1) * e P c x]) := by
  apply Prod.ext <;> ext i
  · change matrixEquiv P.leftHalf (axialPowers b) (axialPowers_injective b hb) c.1 i = _
    rw [matrixEquiv_apply]
    fin_cases i <;> simp [axialPowers, u]
  · change matrixEquiv P.rightHalf (angularPowers b) (angularPowers_injective b hb) c.2 i = _
    rw [matrixEquiv_apply]
    fin_cases i <;> simp [angularPowers, e]

theorem spatial_jet_bound P k :
    ∃ C, 0 < C ∧ ∀ (c : Coeff) (x : ℝ),
      |iteratedDeriv k (u P c) x| ≤ C * ‖c‖ ∧ |iteratedDeriv k (e P c) x| ≤ C * ‖c‖ := by
  obtain ⟨CU, hCU, hU⟩ := correction_derivative_bound (n := 2) P.leftHalf k
  obtain ⟨CE, hCE, hE⟩ := correction_derivative_bound (n := 3) P.rightHalf k
  refine ⟨CU + CE + 1, by linarith, fun c x => ⟨?_, ?_⟩⟩
  · exact (hU c.1 x).trans ((mul_le_mul_of_nonneg_left (norm_fst_le c) hCU).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)))
  · exact (hE c.2 x).trans ((mul_le_mul_of_nonneg_left (norm_snd_le c) hCE).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)))

theorem finite_spatial_jet_bound P N :
    ∃ C, 0 < C ∧ ∀ k ≤ N, ∀ (c : Coeff) (x : ℝ),
      |iteratedDeriv k (u P c) x| ≤ C * ‖c‖ ∧ |iteratedDeriv k (e P c) x| ≤ C * ‖c‖ := by
  choose C hC hA using spatial_jet_bound P
  let K : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), C k
  have hK : 0 < K := by
    have hs : 0 ≤ ∑ k ∈ Finset.range (N + 1), C k := Finset.sum_nonneg (fun k _ => (hC k).le)
    dsimp [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro k hk c x
  have hCK : C k ≤ K := by
    have h := Finset.single_le_sum (fun j _ => (hC j).le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    dsimp [K]
    linarith
  exact ⟨(hA k c x).1.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg c)),
    (hA k c x).2.trans (mul_le_mul_of_nonneg_right hCK (norm_nonneg c))⟩

/-- One fixed nonlinear inverse works for all amplitudes and constant axial
backgrounds, because they have been factored out of the actual moments. -/
theorem exists_normalized_repair P b (hb : GoodExponent b) :
    ∃ (g : Coeff → Coeff) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 ε) ∧ g 0 = 0 ∧
      ∀ d ∈ Metric.ball (0 : Coeff) ε,
        normalizedMap P b (g d) = d ∧ ‖g d‖ ≤ C * ‖d‖ ∧ ‖fderiv ℝ g d‖ ≤ C ∧
        ∀ x, 0 < x → 0 < x ^ b + e P (g d) x := by
  let B := linearEquiv P b hb
  let A := quadraticCLM P
  let β : ℝ := ‖B.symm.toContinuousLinearMap‖ + 1
  let K : ℝ := ‖A‖ + 1
  let r : ℝ := 1 / (4 * β * K)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : ‖A‖ ≤ K := by dsimp [K]; linarith
  have hH : 4 * β * K * r ≤ 1 := by dsimp [r]; field_simp; rfl
  obtain ⟨g, hg, hE, hI⟩ := UniformAngularReset.exists_smooth_solver_on_ball
    B A β K r hβ hK.le hr (show ∀ v, ‖B.symm v‖ ≤ β * ‖v‖ by
        intro v
        exact (B.symm.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) (norm_nonneg v))) hA hH
  obtain ⟨D, hD, hJ⟩ := spatial_jet_bound P 0
  obtain ⟨m, hm, hL⟩ := (fun P ↦ show ∃ m : ℝ, 0 < m ∧ ∀ x ∈ Icc P.left P.right, m ≤ x ^ b by
      apply isCompact_Icc.exists_forall_le'
      · apply continuousOn_id.rpow_const
        intro x hx
        exact Or.inl (ne_of_gt (P.left_pos.trans_le hx.1))
      · intro x hx
        exact rpow_pos_of_pos (P.left_pos.trans_le hx.1) b) P.rightHalf
  let C : ℝ := (1 + D) * (2 * β)
  let ε : ℝ := min (r / (4 * β)) (m / (2 * C))
  have hC : 0 < C := mul_pos (by linarith) (by positivity)
  have hε : 0 < ε := lt_min (div_pos hr (by positivity)) (div_pos hm (by positivity))
  have hB : Metric.ball (0 : Coeff) ε ⊆ Metric.ball 0 (r / (4 * β)) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hC₀ : 2 * β ≤ C := by
    dsimp [C]
    nlinarith only [hβ, hH, hg, hE, hI, hD, hJ, hB]
  have hC₁ : D * (2 * β) ≤ C := by dsimp [C]; linarith
  refine ⟨g, ε, C, hε, hC, hg.mono hB, (show g 0 = 0 by
      have hz := (hE 0 (Metric.mem_ball_self (div_pos hr (by positivity)))).2
      simpa [norm_zero, mul_zero, norm_le_zero_iff] using hz), ?_⟩
  intro d hd
  have hF : ‖g d‖ ≤ 2 * β * ‖d‖ := (hE d (hB hd)).2
  have heq := (hE d (hB hd)).1
  change linearEquiv P b hb (g d) + quadraticCLM P (g d) (g d) = d at heq
  rw [(fun P b hb c ↦ show linearEquiv P b hb c + quadraticCLM P c c = normalizedMap P b c by
      have hUS := correction_square_moment P.leftHalf 0 c.1
      have hES := correction_square_moment P.rightHalf 0 c.2
      have hEP := correction_square_moment P.rightHalf (-1) c.2
      simp [rpow_zero, one_mul] at hUS hES
      rw [linearEquiv_apply]
      apply Prod.ext
      · simp [quadraticCLM, quadraticBilin, normalizedMap]
      · ext i
        fin_cases i <;> simp [quadraticCLM, quadraticBilin, normalizedMap,
          u, e, hUS, hES, hEP, Fin.sum_univ_three] <;> ring)] at heq
  refine ⟨heq, hF.trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg d)), ?_, ?_⟩
  · apply le_trans _ hC₀
    apply norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ 2 * β)
    filter_upwards [Metric.isOpen_ball.mem_nhds (hB hd)] with f hf
    exact hI f hf d (hB hd)
  · intro x hx
    by_cases he : e P (g d) x = 0
    · simpa [he, add_zero] using rpow_pos_of_pos hx b
    have hM := hL x (correction_support P.rightHalf (g d).2 he)
    have hP : |e P (g d) x| ≤ C * ‖d‖ := (hJ (g d) x).2.trans ((mul_le_mul_of_nonneg_left hF hD.le).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC₁ (norm_nonneg d)) : D * ‖g d‖ ≤ C * ‖d‖)
    have hd' : ‖d‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hd
    have hN : C * ‖d‖ < m / 2 := by
      have ht := mul_lt_mul_of_pos_left (hd'.trans_le (min_le_right _ _)) hC
      have hG : C * (m / (2 * C)) = m / 2 := by field_simp
      rwa [hG] at ht
    have hO := neg_abs_le (e P (g d) x)
    linarith

noncomputable def physicalU (P : Patch) (A G : ℝ) (c : Coeff) (x : ℝ) : ℝ := G + A * u P c x
noncomputable def physicalE (P : Patch) (b A : ℝ) (c : Coeff) (x : ℝ) : ℝ := A * (x ^ b + e P c x)

noncomputable def physicalDensity (P : Patch) (b A G : ℝ) (c : Coeff) (x : ℝ) : Debt :=
  ![physicalU P A G c x - G,
    sqrt (2 * x) * (physicalE P b A c x - A * x ^ b),
    physicalU P A G c x * sqrt (2 * x) * physicalE P b A c x - G * sqrt (2 * x) * (A * x ^ b),
    (physicalU P A G c x ^ 2 - physicalE P b A c x ^ 2 / 2) - (G ^ 2 - (A * x ^ b) ^ 2 / 2),
    (physicalE P b A c x ^ 2 - (A * x ^ b) ^ 2) / (2 * x)]

noncomputable def physicalMoments (P : Patch) (b A G : ℝ) (c : Coeff) : Debt :=
  fun i => ∫ x, physicalDensity P b A G c x i

noncomputable def physicalDebt (A G : ℝ) (z : Coeff) : Debt :=
  ![A * z.1 0, sqrt 2 * A * z.2 0,
    sqrt 2 * A ^ 2 * z.1 1 + G * (sqrt 2 * A * z.2 0),
    2 * G * A * z.1 0 - A ^ 2 * z.2 1, A ^ 2 * z.2 2]

noncomputable def normalizedDebt (A G : ℝ) (d : Debt) : Coeff :=
  (![d 0 / A, (d 2 - G * d 1) / (sqrt 2 * A ^ 2)],
    ![d 1 / (sqrt 2 * A), (2 * G * d 0 - d 3) / A ^ 2, d 4 / A ^ 2])

theorem physical_normalized_debt A G (hA : A ≠ 0) d :
    physicalDebt A G (normalizedDebt A G d) = d := by
  have hs : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext i
  fin_cases i <;> simp [physicalDebt, normalizedDebt] <;> field_simp <;> ring

theorem normalized_physical_debt A G (hA : A ≠ 0) c :
    normalizedDebt A G (physicalDebt A G c) = c := by
  have hs : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [physicalDebt, normalizedDebt] <;> field_simp
  ring

noncomputable def physicalEquiv (A G : ℝ) (hA : A ≠ 0) : Coeff ≃L[ℝ] Debt :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := physicalDebt A G
      invFun := normalizedDebt A G
      left_inv := normalized_physical_debt A G hA
      right_inv := physical_normalized_debt A G hA
      map_add' := fun c d => by ext i; fin_cases i <;> simp [physicalDebt] <;> ring
      map_smul' := fun r c => by ext i; fin_cases i <;> simp [physicalDebt, smul_eq_mul] <;> ring }

noncomputable def normalizedDensity (P : Patch) (b : ℝ) (c : Coeff) (x : ℝ) : Coeff :=
  (![u P c x, x ^ (b + 1 / 2) * u P c x],
    ![x ^ (1 / 2 : ℝ) * e P c x,
      x ^ b * e P c x + (1 / 2) * e P c x ^ 2 - u P c x ^ 2,
      x ^ (b - 1) * e P c x + (1 / 2) * (x ^ (-1 : ℝ) * e P c x ^ 2)])

theorem physicalDensity_eq P b A G c x :
    physicalDensity P b A G c x = physicalDebt A G (normalizedDensity P b c x) := by
  by_cases hx : 0 < x
  · have hs : sqrt (2 * x) = sqrt 2 * x ^ (1 / 2 : ℝ) := by
      rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_eq_rpow x]
    have hB : x ^ (b + 1 / 2) = x ^ b * x ^ (1 / 2 : ℝ) := rpow_add hx _ _
    have hA : x ^ (b - 1) = x ^ b * x⁻¹ := by
      rw [sub_eq_add_neg, rpow_add hx, rpow_neg_one]
    ext i
    fin_cases i
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalU]
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalE, hs]
      ring
    · simp only [physicalDensity, normalizedDensity]
      change physicalU P A G c x * sqrt (2 * x) * physicalE P b A c x -
        G * sqrt (2 * x) * (A * x ^ b) =
          sqrt 2 * A ^ 2 * (x ^ (b + 1 / 2) * u P c x) +
            G * (sqrt 2 * A * (x ^ (1 / 2 : ℝ) * e P c x))
      rw [(show physicalU P A G c x * sqrt (2 * x) * physicalE P b A c x -
        G * sqrt (2 * x) * (A * x ^ b) =
        A ^ 2 * (sqrt (2 * x) * x ^ b) * u P c x + G * A * sqrt (2 * x) * e P c x by
          calc
            _ = A ^ 2 * (sqrt (2 * x) * x ^ b) * u P c x + G * A * sqrt (2 * x) * e P c x +
                (A ^ 2 * sqrt (2 * x)) * (u P c x * e P c x) := by
                  unfold physicalU physicalE
                  ring
            _ = _ := by rw [(fun P (c d : Coeff) x ↦ show u P c x * e P d x = 0 by
                by_cases hu : u P c x = 0
                · simp [hu]
                by_cases he : e P d x = 0
                · simp [he]
                have hu' := correction_tsupport P.leftHalf c.1 (subset_tsupport _ hu)
                have he' := correction_tsupport P.rightHalf d.2 (subset_tsupport _ he)
                exact False.elim ((not_lt_of_ge he'.1.le) hu'.2))]; ring), hs, hB]
      ring
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalU, physicalE]
      ring
    · simp [physicalDensity, physicalDebt, normalizedDensity, physicalE, hA, rpow_neg_one]
      field_simp [hx.ne'] ; ring
  · have hu : u P c x = 0 := Classical.byContradiction (fun hn =>
        hx (P.leftHalf.left_pos.trans_le (correction_support P.leftHalf c.1 hn).1))
    ext i
    fin_cases i <;> simp [physicalDensity, physicalDebt, normalizedDensity, physicalU, physicalE, hu, (show e P c x = 0 by
        exact Classical.byContradiction (fun hn =>
          hx (P.rightHalf.left_pos.trans_le (correction_support P.rightHalf c.2 hn).1)))]

theorem integrable_fin_vector {n} (f : ℝ → Fin n → ℝ)
    (hf : ∀ i, Integrable (f · i)) : Integrable f := by
  have heq : f = fun x => ∑ i, f x i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext x j
    simp [Pi.smul_apply, Pi.single_apply]
  rw [heq]
  exact integrable_finsetSum _ (fun i _ => (hf i).smul_const (Pi.single i 1))

theorem integral_fin_apply {n} {f : ℝ → Fin n → ℝ} (hf : Integrable f) i :
    (∫ x, f x) i = ∫ x, f x i :=
  ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).integral_comp_comm hf).symm

theorem integral_fst_apply {f : ℝ → Coeff} (hf : Integrable f) i :
    (∫ x, f x).1 i = ∫ x, (f x).1 i :=
  (((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))).integral_comp_comm hf).symm

theorem integral_snd_apply {f : ℝ → Coeff} (hf : Integrable f) i :
    (∫ x, f x).2 i = ∫ x, (f x).2 i :=
  (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))).integral_comp_comm hf).symm

theorem normalizedDensity_integrable P b c :
    Integrable (normalizedDensity P b c) := by
  have hu := weighted_correction_integrable P.leftHalf 0 c.1
  have huu := weighted_square_integrable P.leftHalf 0 c.1
  have hee := weighted_square_integrable P.rightHalf 0 c.2
  simp [rpow_zero, one_mul] at hu huu hee
  apply Integrable.prodMk <;> apply integrable_fin_vector <;> intro i <;> fin_cases i
  · exact hu
  · exact weighted_correction_integrable P.leftHalf (b + 1 / 2) c.1
  · exact weighted_correction_integrable P.rightHalf (1 / 2) c.2
  · exact ((weighted_correction_integrable P.rightHalf b c.2).add (hee.const_mul (1 / 2))).sub huu
  · exact (weighted_correction_integrable P.rightHalf (b - 1) c.2).add
            ((weighted_square_integrable P.rightHalf (-1) c.2).const_mul (1 / 2))

theorem physicalMoments_eq P b A G (hA : A ≠ 0) c :
    physicalMoments P b A G c = physicalDebt A G (normalizedMap P b c) := by
  have hi := normalizedDensity_integrable P b c
  have h := (physicalEquiv A G hA).toContinuousLinearMap.integral_comp_comm hi
  rw [(fun P b c ↦ show (∫ x, normalizedDensity P b c x) = normalizedMap P b c by
      have hi := normalizedDensity_integrable P b c
      have huu := weighted_square_integrable P.leftHalf 0 c.1
      have hee := weighted_square_integrable P.rightHalf 0 c.2
      simp only [rpow_zero, one_mul] at huu hee
      apply Prod.ext <;> ext i
      · rw [integral_fst_apply hi i]
        fin_cases i <;> rfl
      · rw [integral_snd_apply hi i]
        fin_cases i
        · rfl
        · change (∫ x, x ^ b * e P c x + (1 / 2) * e P c x ^ 2 - u P c x ^ 2) = _
          unfold u e
          have hs := integral_sub ((weighted_correction_integrable P.rightHalf b c.2).add (hee.const_mul (1 / 2))) huu
          simp only [Pi.add_apply] at hs
          rw [hs, integral_add (weighted_correction_integrable P.rightHalf b c.2) (hee.const_mul (1 / 2)), integral_const_mul]
          rfl
        · change (∫ x, x ^ (b - 1) * e P c x + (1 / 2) * (x ^ (-1 : ℝ) * e P c x ^ 2)) = _
          unfold e
          rw [integral_add (weighted_correction_integrable P.rightHalf (b - 1) c.2)
            ((weighted_square_integrable P.rightHalf (-1) c.2).const_mul (1 / 2)), integral_const_mul]
          rfl)] at h
  ext i
  have hc := congrFun h i
  rw [integral_fin_apply ((physicalEquiv A G hA).toContinuousLinearMap.integrable_comp hi) i] at hc
  change (∫ x, physicalDensity P b A G c x i) = _
  simp only [physicalDensity_eq]
  exact hc

theorem physicalDensity_zero_outside P b A G c {x}
    (hx : x ∉ Ioo P.left P.right) : physicalDensity P b A G c x = 0 := by
  rw [physicalDensity_eq]
  ext i
  fin_cases i <;> simp [physicalDebt, normalizedDensity, (show u P c x = 0 by
      apply Classical.byContradiction
      intro hn
      have hs := correction_tsupport P.leftHalf c.1 (subset_tsupport _ hn)
      apply hx
      exact ⟨hs.1, hs.2.trans (by dsimp [Patch.leftHalf, Patch.mid]; linarith [P.ordered])⟩), (show e P c x = 0 by
      apply Classical.byContradiction
      intro hn
      have hs := correction_tsupport P.rightHalf c.2 (subset_tsupport _ hn)
      apply hx
      have hl : P.left < P.rightHalf.left := by dsimp [Patch.rightHalf, Patch.mid]; linarith [P.ordered]
      exact ⟨hl.trans hs.1, hs.2⟩)]

theorem physicalDensity_integrable P b A G (hA : A ≠ 0) c i :
    Integrable (physicalDensity P b A G c · i) := by
  have hi := (physicalEquiv A G hA).toContinuousLinearMap.integrable_comp
    (normalizedDensity_integrable P b c)
  have he := (ContinuousLinearMap.proj i : Debt →L[ℝ] ℝ).integrable_comp hi
  simp [physicalDensity_eq]
  exact he

noncomputable def normalizationLinearMap (A G : ℝ) : Debt →ₗ[ℝ] Coeff where
  toFun := normalizedDebt A G
  map_add' c d := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [normalizedDebt] <;> ring
    · ext i; fin_cases i <;> simp [normalizedDebt] <;> ring
  map_smul' r c := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [normalizedDebt, smul_eq_mul] <;> ring
    · ext i; fin_cases i <;> simp [normalizedDebt, smul_eq_mul] <;> ring

theorem normalizedDebt_contDiffOn {S} {A G} {d : ℝ → Debt}
    (hA : ContDiffOn ℝ ∞ A S) (hG : ContDiffOn ℝ ∞ G S) (hd : ContDiffOn ℝ ∞ d S)
    (hAn : ∀ p ∈ S, A p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => normalizedDebt (A p) (G p) (d p)) S := by
  have hs : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  apply ContDiffOn.prodMk <;> apply contDiffOn_pi.2 <;> intro i <;> fin_cases i
  · exact (contDiffOn_pi.1 hd 0).div hA hAn
  · exact ((contDiffOn_pi.1 hd 2).sub (hG.mul (contDiffOn_pi.1 hd 1))).div
            (contDiffOn_const.mul (hA.pow 2)) (fun p hp => mul_ne_zero hs (pow_ne_zero 2 (hAn p hp)))
  · exact (contDiffOn_pi.1 hd 1).div (contDiffOn_const.mul hA) (fun p hp => mul_ne_zero hs (hAn p hp))
  · exact (((contDiffOn_const.mul hG).mul (contDiffOn_pi.1 hd 0)).sub (contDiffOn_pi.1 hd 3)).div
            (hA.pow 2) (fun p hp => pow_ne_zero 2 (hAn p hp))
  · exact (contDiffOn_pi.1 hd 4).div (hA.pow 2) (fun p hp => pow_ne_zero 2 (hAn p hp))

theorem normalizedDebt_contDiff {A G} {d : ℝ → Debt}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hd : ContDiff ℝ ∞ d)
    (hAn : ∀ p, A p ≠ 0) : ContDiff ℝ ∞ (fun p => normalizedDebt (A p) (G p) (d p)) := contDiffOn_univ.1 (normalizedDebt_contDiffOn hA.contDiffOn hG.contDiffOn hd.contDiffOn (fun p _ => hAn p))

theorem smooth_solver_jet_bound {g : Coeff → Coeff} {r} (hr : 0 < r)
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r)) N :
    ∃ B, 0 < B ∧ ∀ k ≤ N, ∀ z ∈ Metric.closedBall (0 : Coeff) (r / 2),
      ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
  have hC : Metric.closedBall (0 : Coeff) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  choose B hB hA using (show ∀ k, ∃ B, 0 ≤ B ∧
      ∀ z ∈ Metric.closedBall (0 : Coeff) (r / 2), ‖iteratedFDeriv ℝ k g z‖ ≤ B by
      intro k
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Coeff) (r / 2)).exists_bound_of_continuousOn (show ContinuousOn (iteratedFDeriv ℝ k g) (Metric.closedBall (0 : Coeff) (r / 2)) by
          apply ((hg.continuousOn_iteratedFDerivWithin (m := k)
              (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) Metric.isOpen_ball.uniqueDiffOn).mono hC).congr
          intro z hz
          exact (iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball (hC hz)).symm)
      exact ⟨max B 0, le_max_right _ _, fun z hz => (hB z hz).trans (le_max_left _ _)⟩)
  refine ⟨1 + ∑ k ∈ Finset.range (N + 1), B k, ?_, ?_⟩
  · grind [Finset.sum_nonneg]
  · intro k hk z hz
    have hs := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact (hA k z hz).trans (by linarith)

/-- Genuine higher parameter jets of the nonlinear branch are small when
the corresponding normalized-debt jets are small. The stronger input scale
`tau^(N+1)` gives a simple uniform linear output scale for every order `≤N`.
No derivatives of the solution are supplied as hypotheses. -/
theorem smooth_solver_parameter_jets {g : Coeff → Coeff} {r C}
    (hr : 0 < r) (hC : 0 < C) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 r))
    (hvalue : ∀ z ∈ Metric.ball (0 : Coeff) r, ‖g z‖ ≤ C * ‖z‖) N :
    ∃ K, 0 < K ∧ ∀ (f : ℝ → Coeff), ContDiff ℝ ∞ f →
      ∀ (tau x : ℝ), 0 < tau → tau ≤ min 1 (r / 2) →
        (∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ tau ^ (N + 1)) →
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ K * tau := by
  obtain ⟨B, hB, hgb⟩ := smooth_solver_jet_bound hr hg N
  let K : ℝ := C + (N.factorial : ℝ) * B
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro f hf tau x hA hG hfj k hk
  have ht1 : tau ≤ 1 := hG.trans (min_le_left _ _)
  have htr : tau ≤ r / 2 := hG.trans (min_le_right _ _)
  have hI : tau ^ (N + 1) ≤ tau := by
    simpa [pow_one] using pow_le_pow_of_le_one hA.le ht1 (show 1 ≤ N + 1 by omega)
  have hfx : ‖f x‖ ≤ tau := by
    simpa [norm_iteratedFDeriv_zero] using (hfj 0 (Nat.zero_le N)).trans hI
  have hF : f x ∈ Metric.closedBall (0 : Coeff) (r / 2) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hfx.trans htr
  have hD : f x ∈ Metric.ball (0 : Coeff) r := by grind [Metric.mem_ball, dist_zero_right, lt_of_le_of_lt]
  by_cases hk0 : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    exact ((hvalue _ hD).trans (mul_le_mul_of_nonneg_left hfx hC.le)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; exact le_add_of_nonneg_right (by positivity)) hA.le)
  let V : Set ℝ := f ⁻¹' Metric.ball (0 : Coeff) r
  have hV : IsOpen V := Metric.isOpen_ball.preimage hf.continuous
  have hxV : x ∈ V := hD
  have hE := norm_iteratedFDerivWithin_comp_le hg hf.contDiffOn
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)) Metric.isOpen_ball.uniqueDiffOn hV.uniqueDiffOn
    (show MapsTo f V (Metric.ball 0 r) from fun _ hy => hy) hxV (C := B) (D := tau)
    (fun j hj => ?_) (fun j hj hjk => ?_)
  · rw [iteratedFDerivWithin_of_isOpen k hV hxV] at hE
    have hH : (k.factorial : ℝ) * B ≤ (N.factorial : ℝ) * B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hB.le
    have hp : tau ^ k ≤ tau := by
      simpa [pow_one] using pow_le_pow_of_le_one hA.le ht1 (show 1 ≤ k by omega)
    exact (hE.trans (mul_le_mul hH hp (pow_nonneg hA.le k) (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hA.le)
  · rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hD]
    exact hgb j (hj.trans hk) _ hF
  · rw [iteratedFDerivWithin_of_isOpen j hV hxV]
    exact (hfj j (hjk.trans hk)).trans
      (pow_le_pow_of_le_one hA.le ht1 (by omega : j ≤ N + 1))

noncomputable def jetEval {n : ℕ} (P : Patch) (k : ℕ) (x : ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => ∑ i, c i * iteratedDeriv k (bump P i) x
      map_add' := fun c d => by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }

noncomputable def uJetEval (P : Patch) (k : ℕ) (x : ℝ) : Coeff →L[ℝ] ℝ :=
  (jetEval P.leftHalf k x).comp (ContinuousLinearMap.fst ℝ _ _)

noncomputable def eJetEval (P : Patch) (k : ℕ) (x : ℝ) : Coeff →L[ℝ] ℝ :=
  (jetEval P.rightHalf k x).comp (ContinuousLinearMap.snd ℝ _ _)

theorem uJetEval_apply P k x c :
    uJetEval P k x c = iteratedDeriv k (u P c) x :=
  (correction_iteratedDeriv P.leftHalf c.1 k x).symm

theorem eJetEval_apply P k x c :
    eJetEval P k x c = iteratedDeriv k (e P c) x :=
  (correction_iteratedDeriv P.rightHalf c.2 k x).symm

theorem linear_parameter_jet_bound (L : Coeff →L[ℝ] ℝ) {v} {eta : ℝ}
    (hv : ContDiffAt ℝ ∞ v eta) m :
    ‖iteratedFDeriv ℝ m (L ∘ v) eta‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m v eta‖ := by
  rw [L.iteratedFDeriv_comp_left hv (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
  exact L.norm_compContinuousMultilinearMap_le _

/-- Every mixed parameter/radial jet of the actual fixed bump family is
controlled by the corresponding parameter jet of its coefficients. -/
theorem mixed_jet_bound P N :
    ∃ J, 0 < J ∧ ∀ k ≤ N, ∀ (m : ℕ) (v : ℝ → Coeff) (eta : ℝ),
      ContDiffAt ℝ ∞ v eta → ∀ x,
        ‖iteratedFDeriv ℝ m (fun p => iteratedDeriv k (u P (v p)) x) eta‖ ≤
          J * ‖iteratedFDeriv ℝ m v eta‖ ∧
        ‖iteratedFDeriv ℝ m (fun p => iteratedDeriv k (e P (v p)) x) eta‖ ≤
          J * ‖iteratedFDeriv ℝ m v eta‖ := by
  obtain ⟨J, hJ, hA⟩ := finite_spatial_jet_bound P N
  refine ⟨J, hJ, ?_⟩
  intro k hk m v eta hv x
  have heE : (fun p => iteratedDeriv k (e P (v p)) x) = eJetEval P k x ∘ v :=
    funext (fun p => (eJetEval_apply P k x (v p)).symm)
  rw [(funext (fun p => (uJetEval_apply P k x (v p)).symm) : (fun p => iteratedDeriv k (u P (v p)) x) = uJetEval P k x ∘ v), heE]
  exact ⟨(linear_parameter_jet_bound _ hv m).trans (mul_le_mul_of_nonneg_right (show ‖uJetEval P k x‖ ≤ J by
      apply ContinuousLinearMap.opNorm_le_bound _ hJ.le
      intro c
      simpa [uJetEval_apply, norm_eq_abs] using (hA k hk c x).1) (norm_nonneg _)),
    (linear_parameter_jet_bound _ hv m).trans (mul_le_mul_of_nonneg_right (show ‖eJetEval P k x‖ ≤ J by
        apply ContinuousLinearMap.opNorm_le_bound _ hJ.le
        intro c
        simpa [eJetEval_apply, norm_eq_abs] using (hA k hk c x).2) (norm_nonneg _))⟩

theorem u_tsupport_patch P c : tsupport (u P c) ⊆ Ioo P.left P.right := by
  intro x hx
  have hs := correction_tsupport P.leftHalf c.1 hx
  have hm : P.leftHalf.right < P.right := by dsimp [Patch.leftHalf, Patch.mid]; linarith [P.ordered]
  exact ⟨hs.1, hs.2.trans hm⟩

theorem e_tsupport_patch P c : tsupport (e P c) ⊆ Ioo P.left P.right := by
  intro x hx
  have hs := correction_tsupport P.rightHalf c.2 hx
  have hm : P.left < P.rightHalf.left := by dsimp [Patch.rightHalf, Patch.mid]; linarith [P.ordered]
  exact ⟨hm.trans hs.1, hs.2⟩

theorem u_zero_outside P c {x} (hx : x ∉ Ioo P.left P.right) : u P c x = 0 :=
  Classical.byContradiction (fun hn => hx (u_tsupport_patch P c (subset_tsupport _ hn)))

theorem e_zero_outside P c {x} (hx : x ∉ Ioo P.left P.right) : e P c x = 0 :=
  Classical.byContradiction (fun hn => hx (e_tsupport_patch P c (subset_tsupport _ hn)))

theorem physical_edits_tsupport P A c :
    tsupport (A * u P c ·) ⊆ Ioo P.left P.right ∧
    tsupport (A * e P c ·) ⊆ Ioo P.left P.right := by
  constructor
  · apply Subset.trans _ (u_tsupport_patch P c)
    apply closure_mono
    intro x hx hu
    exact hx (by simp [hu])
  · apply Subset.trans _ (e_tsupport_patch P c)
    apply closure_mono
    intro x hx he
    exact hx (by simp [he])

noncomputable def profileChangeDensity (U E dU dE : ℝ → ℝ) (x : ℝ) : Debt :=
  ![(U x + dU x) - U x,
    sqrt (2 * x) * ((E x + dE x) - E x),
    (U x + dU x) * sqrt (2 * x) * (E x + dE x) - U x * sqrt (2 * x) * E x,
    ((U x + dU x) ^ 2 - (E x + dE x) ^ 2 / 2) - ((U x) ^ 2 - (E x) ^ 2 / 2),
    ((E x + dE x) ^ 2 - (E x) ^ 2) / (2 * x)]

/-- Only agreement with the power background on the reserved patch is needed;
the profiles outside the patch are arbitrary and are preserved exactly. -/
theorem local_profile_change P b A G c U E
    (hU : ∀ x ∈ Ioo P.left P.right, U x = G)
    (hE : ∀ x ∈ Ioo P.left P.right, E x = A * x ^ b) x :
    profileChangeDensity U E (A * u P c ·) (A * e P c ·) x =
      physicalDensity P b A G c x := by
  by_cases hx : x ∈ Ioo P.left P.right
  · grind [profileChangeDensity, physicalDensity, physicalU, physicalE]
  · rw [physicalDensity_zero_outside P b A G c hx]
    ext i
    fin_cases i <;> simp [profileChangeDensity, u_zero_outside P c hx, e_zero_outside P c hx]

noncomputable def normalizationCLM (A G : ℝ) : Debt →L[ℝ] Coeff :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ Debt Coeff
    (ContinuousLinearMap.proj i) (normalizedDebt A G (Pi.single i 1))

theorem compact_global_jet_bound {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    S (hS : IsCompact S) {f : ℝ → F} (hf : ContDiff ℝ ∞ f) N :
    ∃ K, 0 < K ∧ JetBounds.FiniteJetBound N f S K := by
  choose B hB hA using (show ∀ j, ∃ B, 0 ≤ B ∧ ∀ p ∈ S, ‖iteratedFDeriv ℝ j f p‖ ≤ B by
      intro j
      obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).continuousOn
      exact ⟨max B 0, le_max_right _ _, fun p hp => (hB p hp).trans (le_max_left _ _)⟩)
  refine ⟨1 + ∑ j ∈ Finset.range (N + 1), B j, ?_, ?_⟩
  · grind [Finset.sum_nonneg]
  · intro j hj p hp
    have hC := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    exact (hA j p hp).trans (by linarith)

/-- The fixed smooth weights in the normalization preserve smallness of every
finite parameter jet. This bridges physical row estimates to the nonlinear
solver's normalized-debt estimates. -/
theorem compact_normalizedDebt_jets S (hS : IsCompact S) {A G : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hAn : ∀ p, A p ≠ 0) N :
    ∃ K, 0 < K ∧ ∀ d, ContDiff ℝ ∞ d → ∀ D, 0 ≤ D →
      JetBounds.FiniteJetBound N d S D →
      JetBounds.FiniteJetBound N (fun p => normalizedDebt (A p) (G p) (d p)) S (K * D) := by
  have hF : ContDiff ℝ ∞ (fun p => normalizationCLM (A p) (G p)) := by
    apply ContDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ Debt Coeff (ContinuousLinearMap.proj i)).contDiff.comp
      (normalizedDebt_contDiff hA hG contDiff_const hAn)
  obtain ⟨B, hB, hFb⟩ := compact_global_jet_bound S hS hF N
  refine ⟨(2 : ℝ) ^ N * B, by positivity, ?_⟩
  intro d hd D hD hdb n hn p hp
  rw [(funext (fun p => ((fun (A G : ℝ) d ↦ show normalizationCLM A G d = normalizedDebt A G d by
      rw [(fun (A G : ℝ) d ↦ show normalizedDebt A G d = ∑ i, d i • normalizedDebt A G (Pi.single i 1) by
          have h : (∑ i, d i • (Pi.single i (1 : ℝ) : Debt)) = d := by
            ext j
            simp [Pi.smul_apply, Pi.single_apply]
          have he := congrArg (normalizationLinearMap A G) h
          rw [map_sum] at he
          simp [map_smul] at he
          exact he.symm)]
      rfl) (A p) (G p) (d p)).symm) : (fun p => normalizedDebt (A p) (G p) (d p)) =
      fun p => normalizationCLM (A p) (G p) (d p))]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun p => normalizationCLM (A p) (G p)) p‖ *
          ‖iteratedFDeriv ℝ (n - i) d p‖ :=
      norm_iteratedFDeriv_clm_apply hF hd p (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFb i (hin.trans hn) p hp) (Nat.cast_nonneg _))
        (hdb (n - i) ((Nat.sub_le _ _).trans hn) p hp) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ n * B * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ ((2 : ℝ) ^ N * B) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn) hB.le) hD

end NavierStokes.FiveProfileMoments
