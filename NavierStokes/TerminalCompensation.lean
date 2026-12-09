module

public import NavierStokes.HeatTailEdit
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
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra
public import Mathlib.Tactic.FinCases
open Real

@[expose] public section

/-!
# Three exact terminal compensation moments

Three constructed, separated additive bumps in a positive interval repair the
pressure, energy, and angular moments. Factoring out the positive shaped-wait
amplitude leaves one fixed quadratic map, so its smooth inverse and estimates
are uniform in the transverse parameter.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NavierStokes.TerminalCompensation
open scoped BigOperators ContDiff Topology

abbrev Coeff := Fin 3 → ℝ

/-- An arbitrary reserved interval in the normalized positive radial coordinate. -/
structure Patch where
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  ordered : left < right

noncomputable def lower (P : Patch) (j : Fin 3) : ℝ :=
  P.left + (2 * (j.val : ℝ) + 1) * (P.right - P.left) / 7

noncomputable def upper (P : Patch) (j : Fin 3) : ℝ :=
  P.left + (2 * (j.val : ℝ) + 2) * (P.right - P.left) / 7

theorem lower_gt_left P j : P.left < lower P j := by
  fin_cases j <;> simp [lower]
  · linarith [P.ordered]
  · norm_num
    linarith [P.ordered]
  · norm_num
    linarith [P.ordered]

theorem lower_lt_upper P j : lower P j < upper P j := by
  dsimp [lower, upper]
  linarith [P.ordered]

theorem upper_lt_right P j : upper P j < P.right := by
  fin_cases j <;> simp [upper]
  · linarith [P.ordered]
  · norm_num
    linarith [P.ordered]
  · norm_num
    linarith [P.ordered]

theorem intervals_separated P i j (hij : i < j) :
    upper P i ≤ lower P j := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num <;> dsimp [upper, lower] <;> norm_num <;> linarith [P.ordered]

noncomputable def bump (P : Patch) (j : Fin 3) : ℝ → ℝ :=
  LocalizedMomentRepair.bump (lower P j) (upper P j)

theorem bump_contDiff P j : ContDiff ℝ ∞ (bump P j) :=
  LocalizedMomentRepair.bump_contDiff _ _

theorem bump_tsupport P j :
    tsupport (bump P j) ⊆ Ioo (lower P j) (upper P j) :=
  LocalizedMomentRepair.bump_tsupport_subset_open _ _ (lower_lt_upper P j)

theorem bump_support_patch P j :
    support (bump P j) ⊆ Icc P.left P.right := by grind [bump_tsupport, subset_tsupport, lower_gt_left, upper_lt_right]

theorem bumps_disjoint P i j (hij : i ≠ j) x :
    bump P i x * bump P j x = 0 := by
  by_cases hi : bump P i x = 0
  · simp [hi]
  by_cases hj : bump P j x = 0
  · simp [hj]
  have hix := bump_tsupport P i (subset_tsupport _ hi)
  have hjx := bump_tsupport P j (subset_tsupport _ hj)
  rcases lt_or_gt_of_ne hij with h | h
  · have hs := intervals_separated P i j h
    linarith [hix.2, hjx.1]
  · have hs := intervals_separated P j i h
    linarith [hjx.2, hix.1]

noncomputable def correction (P : Patch) (c : Coeff) (x : ℝ) : ℝ :=
  ∑ j, c j * bump P j x

theorem correction_contDiff P c :
    ContDiff ℝ ∞ (correction P c) :=
  ContDiff.sum (fun j _ => contDiff_const.mul (bump_contDiff P j))

theorem correction_support P c :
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

theorem correction_tsupport P c :
    tsupport (correction P c) ⊆ Ioo P.left P.right := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (LocalizedMomentRepair.repairRegion_subset_open (lower P) (upper P)
      (lower_lt_upper P) ((closure_minimal (show support (correction P c) ⊆ LocalizedMomentRepair.repairRegion (lower P) (upper P) by
            intro x hx
            by_contra hA
            apply hx
            apply Finset.sum_eq_zero
            intro j _
            have hb : bump P j x = 0 := by
              by_contra hn
              exact hA (mem_iUnion.2 ⟨j,
                LocalizedMomentRepair.bump_support_subset _ _ (lower_lt_upper P j) hn⟩)
            simp [hb])
          (LocalizedMomentRepair.repairRegion_isCompact (lower P) (upper P)).isClosed) hx))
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

theorem weighted_bump_integrable P (s : ℝ) j :
    Integrable (fun x => x ^ s * bump P j x) :=
  weighted_integrable P s _ (bump_contDiff P j).continuous (bump_support_patch P j)

theorem weighted_bump_sq_integrable P (s : ℝ) j :
    Integrable (fun x => x ^ s * (bump P j x) ^ 2) := by
  apply weighted_integrable P s _ ((bump_contDiff P j).continuous.pow 2)
  intro x hx
  apply bump_support_patch P j
  intro hz
  exact hx (by simp [hz])

theorem correction_square P c x :
    (correction P c x) ^ 2 = ∑ j, (c j) ^ 2 * (bump P j x) ^ 2 := by grind [correction, Fin.sum_univ_three, bumps_disjoint]

noncomputable def bumpMoment (P : Patch) (s : ℝ) (j : Fin 3) : ℝ :=
  ∫ x, x ^ s * bump P j x

noncomputable def squareMoment (P : Patch) (s : ℝ) (j : Fin 3) : ℝ :=
  ∫ x, x ^ s * (bump P j x) ^ 2

theorem correction_moment P s c :
    (∫ x, x ^ s * correction P c x) = ∑ j, c j * bumpMoment P s j := by
  have hf : (fun x => x ^ s * correction P c x) =
      (fun x => ∑ j, c j * (x ^ s * bump P j x)) := by
    funext x
    simp [correction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, integral_finsetSum]
  · simp [integral_const_mul, bumpMoment]
  · intro j _
    exact (weighted_bump_integrable P s j).const_mul _

theorem correction_square_moment P s c :
    (∫ x, x ^ s * (correction P c x) ^ 2) = ∑ j, (c j) ^ 2 * squareMoment P s j := by
  have hf : (fun x => x ^ s * (correction P c x) ^ 2) =
      (fun x => ∑ j, (c j) ^ 2 * (x ^ s * (bump P j x) ^ 2)) := by
    funext x
    rw [correction_square, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, integral_finsetSum]
  · simp [integral_const_mul, squareMoment]
  · intro j _
    exact (weighted_bump_sq_integrable P s j).const_mul _

noncomputable def slope (lam : ℝ) : ℝ := -1 / 2 - lam

noncomputable def powers (lam : ℝ) : Coeff := ![-1 + slope lam, slope lam, 1 / 2]

noncomputable def linearMatrix (P : Patch) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LocalizedMomentRepair.matrix (powers lam) (lower P) (upper P)

/-- The three powers are those of pressure, energy, and angular momentum. -/
theorem linearMatrix_det_ne_zero P lam (hlam : 0 ≤ lam) :
    (linearMatrix P lam).det ≠ 0 := LocalizedMomentRepair.matrix_det_ne_zero (powers lam) (lower P) (upper P)
    ((show Injective (powers lam) by
        intro i j hij
        fin_cases i <;> fin_cases j <;> norm_num [powers, slope] at hij <;> norm_num <;> linarith)) (fun j => P.left_pos.trans (lower_gt_left P j))
    (lower_lt_upper P) (intervals_separated P)

noncomputable def linearEquiv (P : Patch) (lam : ℝ) (hlam : 0 ≤ lam) :
    Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (linearMatrix P lam).mulVec
      invFun := (linearMatrix P lam)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c => Matrix.mulVec_smul _ r c
      left_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.2 (linearMatrix_det_ne_zero P lam hlam)), Matrix.one_mulVec]
      right_inv := fun c => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.2 (linearMatrix_det_ne_zero P lam hlam)), Matrix.one_mulVec] }

theorem linearEquiv_apply P lam hlam c :
    linearEquiv P lam hlam c = (linearMatrix P lam).mulVec c := rfl

attribute [local simp] Fin.sum_univ_three

noncomputable def quadraticBilin (P : Patch) : Coeff →ₗ[ℝ] Coeff →ₗ[ℝ] Coeff where
  toFun c :=
    { toFun := fun d =>
        ![(1 / 2) * ∑ j, squareMoment P (-1) j * c j * d j,
          (1 / 2) * ∑ j, squareMoment P 0 j * c j * d j, 0]
      map_add' := fun d e => by
        ext i
        fin_cases i <;> simp [Pi.add_apply] <;> ring
      map_smul' := fun r d => by
        ext i
        fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring }
  map_add' c d := by
    ext e i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r c := by
    ext e i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

noncomputable def quadraticCLM (P : Patch) : Coeff →L[ℝ] Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Coeff) (F' := Coeff)).toLinearMap.comp
      (quadraticBilin P))

theorem quadraticCLM_apply P c d :
    quadraticCLM P c d =
      ![(1 / 2) * ∑ j, squareMoment P (-1) j * c j * d j,
        (1 / 2) * ∑ j, squareMoment P 0 j * c j * d j, 0] := rfl

noncomputable def baseProfile (lam x : ℝ) : ℝ := x ^ slope lam

/-- One half of a squared-profile change, against a power weight. -/
noncomputable def weightedChange (P : Patch) (lam : ℝ) (c : Coeff) (w x : ℝ) : ℝ :=
  x ^ w * ((baseProfile lam x + correction P c x) ^ 2 - (baseProfile lam x) ^ 2) / 2

theorem weightedChange_identity P lam c w x :
    weightedChange P lam c w x =
      x ^ (w + slope lam) * correction P c x + x ^ w * (correction P c x) ^ 2 / 2 := by
  by_cases hc : correction P c x = 0
  · simp [weightedChange, hc]
  rw [rpow_add (P.left_pos.trans_le (correction_support P c hc).1 : 0 < x)]
  unfold weightedChange baseProfile
  ring

theorem weighted_correction_integrable P (s : ℝ) c :
    Integrable (fun x => x ^ s * correction P c x) :=
  weighted_integrable P s _ (correction_contDiff P c).continuous (correction_support P c)

theorem weighted_correction_sq_integrable P (s : ℝ) c :
    Integrable (fun x => x ^ s * (correction P c x) ^ 2) := by
  apply weighted_integrable P s _ ((correction_contDiff P c).continuous.pow 2)
  intro x hx
  apply correction_support P c
  intro hz
  exact hx (by simp [hz])

theorem weightedChange_integrable P lam c w :
    Integrable (weightedChange P lam c w) := by
  simp [funext (weightedChange_identity P lam c w)]
  exact (weighted_correction_integrable P (w + slope lam) c).add
    ((weighted_correction_sq_integrable P w c).div_const 2)

/-- Actual normalized pressure, energy, and angular moment changes. -/
noncomputable def momentMap (P : Patch) (lam : ℝ) (c : Coeff) : Coeff :=
  ![∫ x, weightedChange P lam c (-1) x,
    ∫ x, weightedChange P lam c 0 x,
    ∫ x, x ^ (1 / 2 : ℝ) * correction P c x]

theorem correction_iteratedDeriv P c k x :
    iteratedDeriv k (correction P c) x = ∑ j, c j * iteratedDeriv k (bump P j) x := by
  change iteratedDeriv k (∑ j, c j * bump P j ·) x = _
  rw [LocalizedMomentRepair.iteratedDeriv_finite_sum Finset.univ
    (fun j x => c j * bump P j x)
    (fun j => contDiff_const.mul (bump_contDiff P j)) k x]
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedDeriv_const_mul
    (c j) ((bump_contDiff P j).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt

theorem correction_derivative_bound P k :
    ∃ C, 0 ≤ C ∧ ∀ (c : Coeff) (x : ℝ),
      |iteratedDeriv k (correction P c) x| ≤ C * ‖c‖ := by
  have hb : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x,
      |iteratedDeriv k (bump P j) x| ≤ C := fun j =>
    LocalizedMomentRepair.smooth_compact_derivative_bound _ (bump_contDiff P j)
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support_patch P j)) k
  choose C hC hA using hb
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j), fun c x => ?_⟩
  rw [correction_iteratedDeriv]
  calc
    |∑ j, c j * iteratedDeriv k (bump P j) x| ≤
        ∑ j, |c j * iteratedDeriv k (bump P j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖c‖ * C j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hA j x) (abs_nonneg _) (norm_nonneg _)
      simpa [norm_eq_abs] using norm_le_pi_norm c j
    _ = (∑ j, C j) * ‖c‖ := by rw [← Finset.mul_sum, mul_comm]

theorem correction_first_jet_bound P :
    ∃ D, 0 < D ∧ ∀ (c : Coeff) (x : ℝ),
      |correction P c x| ≤ D * ‖c‖ ∧ |deriv (correction P c) x| ≤ D * ‖c‖ := by
  obtain ⟨C₀, hC₀, hb₀⟩ := correction_derivative_bound P 0
  obtain ⟨C₁, hC₁, hb₁⟩ := correction_derivative_bound P 1
  refine ⟨C₀ + C₁ + 1, by linarith, fun c x => ⟨?_, ?_⟩⟩
  · exact (hb₀ c x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c))
  · have ht : |iteratedDeriv 1 (correction P c) x| ≤ (C₀ + C₁ + 1) * ‖c‖ :=
      (hb₁ c x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c))
    simpa [iteratedDeriv_one] using ht

theorem baseProfile_positive lam {x} (hx : 0 < x) :
    0 < baseProfile lam x := rpow_pos_of_pos hx _

/-- A single smooth inverse repairs all three actual moments and has uniform
value, derivative, and spatial first-jet bounds. Smallness also preserves positivity. -/
theorem exists_normalized_compensation P lam (hlam : 0 ≤ lam) :
    ∃ (g : Coeff → Coeff) (ε C : ℝ), 0 < ε ∧ 0 < C ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 ε) ∧ g 0 = 0 ∧
      ∀ d ∈ Metric.ball (0 : Coeff) ε,
        momentMap P lam (g d) = d ∧ ‖g d‖ ≤ C * ‖d‖ ∧ ‖fderiv ℝ g d‖ ≤ C ∧
        ∀ x,
          (|correction P (g d) x| ≤ C * ‖d‖ ∧
            |deriv (correction P (g d)) x| ≤ C * ‖d‖) ∧
          (0 < x → 0 < baseProfile lam x + correction P (g d) x) := by
  let B := linearEquiv P lam hlam
  let A := quadraticCLM P
  let β : ℝ := ‖B.symm.toContinuousLinearMap‖ + 1
  let K : ℝ := ‖A‖ + 1
  let r : ℝ := 1 / (4 * β * K)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hN : ∀ v, ‖B.symm v‖ ≤ β * ‖v‖ := by
    intro v
    exact (B.symm.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) (norm_nonneg v))
  have hA : ‖A‖ ≤ K := by dsimp [K]; linarith
  have hJ : 4 * β * K * r ≤ 1 := by dsimp [r]; field_simp; rfl
  obtain ⟨g, hg, hF, hL⟩ := UniformAngularReset.exists_smooth_solver_on_ball
    B A β K r hβ hK.le hr hN hA hJ
  obtain ⟨D, hD, hI⟩ := correction_first_jet_bound P
  obtain ⟨m, hm, hO⟩ := (show ∃ m, 0 < m ∧ ∀ x ∈ Icc P.left P.right, m ≤ baseProfile lam x by
      apply isCompact_Icc.exists_forall_le'
      · apply continuousOn_id.rpow_const
        intro x hx
        exact Or.inl (ne_of_gt (P.left_pos.trans_le hx.1))
      · intro x hx
        exact baseProfile_positive lam (P.left_pos.trans_le hx.1))
  let C : ℝ := (1 + D) * (2 * β)
  let ε : ℝ := min (r / (4 * β)) (m / (2 * C))
  have hC : 0 < C := mul_pos (by linarith) (by positivity)
  have hε : 0 < ε := lt_min (div_pos hr (by positivity)) (div_pos hm (by positivity))
  have hB : Metric.ball (0 : Coeff) ε ⊆ Metric.ball 0 (r / (4 * β)) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hC₀ : 2 * β ≤ C := by
    dsimp [C]
    nlinarith only [hβ, hN, hJ, hg, hF, hL, hD, hI, hB]
  have hC₁ : D * (2 * β) ≤ C := by dsimp [C]; linarith
  have hM : g 0 = 0 := by
    have hz := (hF 0 (Metric.mem_ball_self (div_pos hr (by positivity)))).2
    simpa only [norm_zero, mul_zero, norm_le_zero_iff] using hz
  refine ⟨g, ε, C, hε, hC, hg.mono hB, hM, ?_⟩
  intro d hd
  have hG : ‖g d‖ ≤ (2 * β) * ‖d‖ := (hF d (hB hd)).2
  have hE : D * ‖g d‖ ≤ C * ‖d‖ :=
    (mul_le_mul_of_nonneg_left hG hD.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₁ (norm_nonneg d))
  have heq := (hF d (hB hd)).1
  change linearEquiv P lam hlam (g d) + quadraticCLM P (g d) (g d) = d at heq
  rw [(fun P lam hlam c ↦ show linearEquiv P lam hlam c + quadraticCLM P c c = momentMap P lam c by
      rw [linearEquiv_apply, quadraticCLM_apply]
      ext i
      have linearMatrix_entry (P : Patch) (lam : ℝ) (i j : Fin 3) :
          linearMatrix P lam i j = bumpMoment P (powers lam i) j := rfl
      fin_cases i <;>
        simp [momentMap, (fun P lam c w ↦ show (∫ x, weightedChange P lam c w x) =
            (∑ j, c j * bumpMoment P (w + slope lam) j) +
              (∑ j, (c j) ^ 2 * squareMoment P w j) / 2 by
            simp only [funext (weightedChange_identity P lam c w)]
            rw [integral_add (weighted_correction_integrable P (w + slope lam) c)
              ((weighted_correction_sq_integrable P w c).div_const 2), integral_div,
              correction_moment, correction_square_moment]), correction_moment, Matrix.mulVec, dotProduct,
          linearMatrix_entry, powers] <;> ring)] at heq
  refine ⟨heq, hG.trans (mul_le_mul_of_nonneg_right hC₀ (norm_nonneg d)), ?_, ?_⟩
  · apply le_trans _ hC₀
    apply norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ 2 * β)
    filter_upwards [Metric.isOpen_ball.mem_nhds (hB hd)] with e he
    exact hL e he d (hB hd)
  · intro x
    have hP := (hI (g d) x).1.trans hE
    refine ⟨⟨hP, (hI (g d) x).2.trans hE⟩, ?_⟩
    intro hx
    by_cases hc : correction P (g d) x = 0
    · simpa only [hc, add_zero] using baseProfile_positive lam hx
    have hQ := hO x (correction_support P (g d) hc)
    have hd' : ‖d‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hd
    have hR : C * ‖d‖ < m / 2 := by
      have ht := mul_lt_mul_of_pos_left (hd'.trans_le (min_le_right _ _)) hC
      have hH : C * (m / (2 * C)) = m / 2 := by field_simp
      rwa [hH] at ht
    have hS := neg_abs_le (correction P (g d) x)
    linarith

/-- Evaluation of the finite bump combination is an actual bounded linear map. -/
noncomputable def correctionCLM (P : Patch) (x : ℝ) : Coeff →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => correction P c x
      map_add' := fun c d => by
        simp only [correction, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [correction, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
          RingHom.id_apply] }

theorem correction_family_contDiffOn P {U} {c : ℝ → Coeff}
    (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun z => correction P (c z.1) z.2) (U ×ˢ univ) := by
  apply ContDiffOn.sum
  intro j _
  exact ((contDiffOn_pi.1 hc j).comp contDiffOn_fst (fun z hz => hz.1)).mul
    ((bump_contDiff P j).comp_contDiffOn contDiffOn_snd)

/-- The physical profile uses the actual additive bumps at scale `R`. -/
noncomputable def physicalProfile (P : Patch) (lam R a : ℝ) (c : Coeff) (X : ℝ) : ℝ :=
  a * (baseProfile lam (X / R) + correction P c (X / R))

noncomputable def cleanProfile (lam R a X : ℝ) : ℝ := a * baseProfile lam (X / R)

noncomputable def physicalMoments (P : Patch) (lam R a : ℝ) (c : Coeff) : Coeff :=
  ![∫ X, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X,
    ∫ X, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2,
    ∫ X, sqrt (2 * X) * (physicalProfile P lam R a c X - cleanProfile lam R a X)]

theorem integral_rescale R (hR : 0 < R) (F : ℝ → ℝ) :
    (∫ X, F X) = R * ∫ x, F (R * x) := by
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hR), smul_eq_mul]
  field_simp

theorem pressure_density_rescale P lam R a (hR : 0 < R)
    c x :
    ((physicalProfile P lam R a c (R * x)) ^ 2 - (cleanProfile lam R a (R * x)) ^ 2) /
        (R * x) = (2 * a ^ 2 / R) * weightedChange P lam c (-1) x := by
  simp [physicalProfile, cleanProfile, mul_div_cancel_left₀ x hR.ne',
    weightedChange, rpow_neg_one, div_eq_mul_inv]
  ring

theorem energy_density_rescale P lam R a (hR : 0 < R)
    c x :
    (physicalProfile P lam R a c (R * x)) ^ 2 - (cleanProfile lam R a (R * x)) ^ 2 =
      (2 * a ^ 2) * weightedChange P lam c 0 x := by
  simp [physicalProfile, cleanProfile, mul_div_cancel_left₀ x hR.ne',
    weightedChange, rpow_zero]
  ring

theorem angular_density_rescale P lam R a (hR : 0 < R)
    c x :
    sqrt (2 * (R * x)) *
      (physicalProfile P lam R a c (R * x) - cleanProfile lam R a (R * x)) =
      (sqrt (2 * R) * a) * (x ^ (1 / 2 : ℝ) * correction P c x) := by grind [physicalProfile, cleanProfile, mul_div_cancel_left₀ x hR.ne', ← mul_assoc, sqrt_eq_rpow, mul_div_cancel_left₀, sqrt_mul]

/-- The normalization constants follow from the actual change of variable `X=R*x`. -/
theorem physicalMoments_eq P lam R a (hR : 0 < R) c :
    physicalMoments P lam R a c =
      ![2 * a ^ 2 * momentMap P lam c 0,
        2 * R * a ^ 2 * momentMap P lam c 1,
        R * sqrt (2 * R) * a * momentMap P lam c 2] := by
  ext i
  fin_cases i
  · change (∫ X, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X) =
      2 * a ^ 2 * ∫ x, weightedChange P lam c (-1) x
    rw [integral_rescale R hR]
    simp only [pressure_density_rescale P lam R a hR c, integral_const_mul]
    field_simp
  · change (∫ X, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) =
      2 * R * a ^ 2 * ∫ x, weightedChange P lam c 0 x
    rw [integral_rescale R hR]
    simp only [energy_density_rescale P lam R a hR c, integral_const_mul]
    ring
  · change (∫ X, sqrt (2 * X) *
      (physicalProfile P lam R a c X - cleanProfile lam R a X)) =
      R * sqrt (2 * R) * a * ∫ x, x ^ (1 / 2 : ℝ) * correction P c x
    rw [integral_rescale R hR]
    simp only [angular_density_rescale P lam R a hR c, integral_const_mul]
    ring

noncomputable def normalizationFactors (R a : ℝ) : Coeff :=
  ![(2 * a ^ 2)⁻¹, (2 * R * a ^ 2)⁻¹, (R * sqrt (2 * R) * a)⁻¹]

/-- Signed debts are negated so that their sum with the patch changes is zero. -/
noncomputable def normalizedDebt (R a : ℝ) (d : Coeff) : Coeff :=
  -(normalizationFactors R a * d)

theorem physicalMoments_cancel P lam R a (hR : 0 < R) (ha : 0 < a)
    c d (heq : momentMap P lam c = normalizedDebt R a d) :
    physicalMoments P lam R a c + d = 0 := by
  have hs : sqrt (2 * R) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
  have cancel (t y : ℝ) (ht : t ≠ 0) : t * (-(t⁻¹ * y)) + y = 0 := by aesop
  rw [physicalMoments_eq P lam R a hR c, heq]
  ext i
  fin_cases i
  · exact cancel (2 * a ^ 2) (d 0) (by positivity)
  · exact cancel (2 * R * a ^ 2) (d 1) (by positivity)
  · exact cancel (R * sqrt (2 * R) * a) (d 2) (by positivity)

/-- Radial normalization, independent of the shaped-wait amplitude. -/
noncomputable def scaledDebt (R : ℝ) (d : Coeff) : Coeff :=
  ![d 0, d 1 / R, d 2 / (R * sqrt (2 * R))]

noncomputable def amplitudeFactors (a : ℝ) : Coeff :=
  ![(2 * a ^ 2)⁻¹, (2 * a ^ 2)⁻¹, a⁻¹]

noncomputable def amplitudeDebt (a : ℝ) (v : Coeff) : Coeff := -(amplitudeFactors a * v)

theorem normalizedDebt_eq R a d :
    normalizedDebt R a d = amplitudeDebt a (scaledDebt R d) := by
  ext i
  fin_cases i <;> simp [normalizedDebt, normalizationFactors, amplitudeDebt, amplitudeFactors,
    scaledDebt, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem amplitudeFactors_contDiffOn {U} {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hpos : ∀ η ∈ U, 0 < a η) :
    ContDiffOn ℝ ∞ (fun η => amplitudeFactors (a η)) U := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact (contDiffOn_const.mul (ha.pow 2)).inv (fun η hη => by have := hpos η hη; positivity)
  · exact (contDiffOn_const.mul (ha.pow 2)).inv (fun η hη => by have := hpos η hη; positivity)
  · exact ha.inv (fun η hη => (hpos η hη).ne')

/-- All three physical moment changes are genuine integrable functions. -/
theorem physicalMoments_integrable P lam R a (hR : 0 < R) c :
    Integrable (fun X => ((physicalProfile P lam R a c X) ^ 2 -
      (cleanProfile lam R a X) ^ 2) / X) ∧
    Integrable (fun X => (physicalProfile P lam R a c X) ^ 2 -
      (cleanProfile lam R a X) ^ 2) ∧
    Integrable (fun X => sqrt (2 * X) *
      (physicalProfile P lam R a c X - cleanProfile lam R a X)) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (integrable_comp_mul_left_iff _ hR.ne').1
  · simp only [pressure_density_rescale P lam R a hR c]
    exact (weightedChange_integrable P lam c (-1)).const_mul _
  · simp only [energy_density_rescale P lam R a hR c]
    exact (weightedChange_integrable P lam c 0).const_mul _
  · simp only [angular_density_rescale P lam R a hR c]
    exact (weighted_correction_integrable P (1 / 2) c).const_mul _

/-- The whole-line definitions equal the usual positive-radius moment integrals. -/
theorem physicalMoments_positive_radius P lam R a (hR : 0 < R) c :
    physicalMoments P lam R a c =
      ![∫ X in Ioi 0, ((physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2) / X,
        ∫ X in Ioi 0, (physicalProfile P lam R a c X) ^ 2 - (cleanProfile lam R a X) ^ 2,
        ∫ X in Ioi 0, sqrt (2 * X) *
          (physicalProfile P lam R a c X - cleanProfile lam R a X)] := by
  ext i
  fin_cases i <;> symm <;>
    apply setIntegral_eq_integral_of_forall_compl_eq_zero <;>
    intro X hX <;>
    rw [(fun {X : ℝ} (hX : X ≤ 0) ↦ show physicalProfile P lam R a c X = cleanProfile lam R a X by
        apply (fun P (lam R a : ℝ) c X
            (hX : X / R ∉ Ioo P.left P.right) ↦ show physicalProfile P lam R a c X = cleanProfile lam R a X by
            have hz : correction P c (X / R) = 0 := by
              by_contra hn
              exact hX (correction_tsupport P c (subset_tsupport _ hn))
            simp [physicalProfile, cleanProfile, hz, add_zero])
        intro hx
        have hA := div_nonpos_of_nonpos_of_nonneg hX hR.le
        linarith [hx.1, P.left_pos]) (le_of_not_gt hX)] <;> simp

end NavierStokes.TerminalCompensation
