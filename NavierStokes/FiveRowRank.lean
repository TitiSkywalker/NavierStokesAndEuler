module

public import NavierStokes.LocalizedMomentRepair
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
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
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Fin
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Tactic.FinCases
open Real

@[expose] public section

/-!
# The five-row rank repair on an unaltered power-law patch

For `V(R) = C R^(-1 - 2 lam)` and `G = 0`, the five linear rows of
the manuscript are solved by two concrete smooth compactly supported functions.
The three angular and two axial powers are proved distinct when `lam > 0`.
No nonsingularity or preimage is assumed: the profiles use the constructed
localized moment inverse.
-/

noncomputable section

open scoped BigOperators ContDiff
open Set Function MeasureTheory

namespace NavierStokes.FiveRowRank
open scoped BigOperators ContDiff

/-- The three debts, in the order `(P, Jθ, Jz)`. -/
abbrev Debt := Fin 3 → ℝ

/-- A positive mesh with unused gaps between the correction intervals. -/
def cellStep (a b : ℝ) (n : ℕ) : ℝ := (b - a) / (2 * (n : ℝ) + 1)

def cellLower {n : ℕ} (a b : ℝ) (j : Fin n) : ℝ :=
  a + (2 * (j.val : ℝ) + 1) * cellStep a b n

def cellUpper {n : ℕ} (a b : ℝ) (j : Fin n) : ℝ :=
  a + (2 * (j.val : ℝ) + 2) * cellStep a b n

theorem cellStep_pos a b (hab : a < b) n : 0 < cellStep a b n := by
  apply div_pos (sub_pos.2 hab)
  positivity

theorem cellLower_gt {n} a b (hab : a < b) (j : Fin n) :
    a < cellLower a b j := by
  have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hd := cellStep_pos a b hab n
  unfold cellLower
  nlinarith

theorem cell_lower_lt_upper {n} a b (hab : a < b) (j : Fin n) :
    cellLower a b j < cellUpper a b j := by
  have hd := cellStep_pos a b hab n
  unfold cellLower cellUpper
  linarith

theorem cellUpper_lt {n} a b (hab : a < b) (j : Fin n) :
    cellUpper a b j < b := by
  have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hd := cellStep_pos a b hab n
  have hm := (show (2 * (n : ℝ) + 1) * cellStep a b n = b - a by
      unfold cellStep
      have hn : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp)
  unfold cellUpper
  nlinarith

theorem cell_separated {n} a b (hab : a < b)
    (i j : Fin n) (hij : i < j) : cellUpper a b i ≤ cellLower a b j := by
  have hA : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have hd := cellStep_pos a b hab n
  unfold cellUpper cellLower
  nlinarith

theorem cell_positive {n} a b (ha : 0 < a) (hab : a < b)
    (j : Fin n) : 0 < cellLower a b j :=
  ha.trans (cellLower_gt a b hab j)

theorem cell_union_subset {n} a b (hab : a < b) :
    (⋃ j : Fin n, Ioo (cellLower a b j) (cellUpper a b j)) ⊆ Ioo a b := by grind [mem_iUnion, cellLower_gt, cellUpper_lt]

def angularPowers (lam : ℝ) : Fin 3 → ℝ := ![2, -2 - 2 * lam, -2 * lam]
def axialPowers (lam : ℝ) : Fin 2 → ℝ := ![1, 1 - 2 * lam]

theorem angularPowers_injective lam (hlam : 0 < lam) : Injective (angularPowers lam) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [angularPowers] <;> linarith

theorem axialPowers_injective lam (hlam : 0 < lam) : Injective (axialPowers lam) := by simp [axialPowers]; grind [axialPowers]

/-- Normalized angular moments, including the signs of the pressure and axial rows. -/
def angularDebt (C : ℝ) (d : Debt) : Fin 3 → ℝ := ![0, -(d 0) / (2 * C), d 2 / C]

/-- Normalized axial moments. -/
def axialDebt (C : ℝ) (d : Debt) : Fin 2 → ℝ := ![0, -(d 1) / C]

/-- The angular increment `∆v_m`, constructed from three separated smooth bumps. -/
def deltaV (lam C a b : ℝ) (d : Debt) : ℝ → ℝ :=
  LocalizedMomentRepair.repair (angularPowers lam) (cellLower a b) (cellUpper a b)
    (angularDebt C d)

/-- The desired axial increment `γ_d`, constructed from two separated smooth bumps. -/
def gamma (lam C a b : ℝ) (d : Debt) : ℝ → ℝ :=
  LocalizedMomentRepair.repair (axialPowers lam) (cellLower a b) (cellUpper a b)
    (axialDebt C d)

/-- The unaltered power-law angular mean on the repair patch. -/
def background (lam C R : ℝ) : ℝ := C * R ^ (-1 - 2 * lam)

theorem gamma_contDiff lam C a b d : ContDiff ℝ ∞ (gamma lam C a b d) :=
  LocalizedMomentRepair.repair_contDiff _ _ _ _

theorem deltaV_tsupport_subset lam C a b d (hab : a < b) :
    tsupport (deltaV lam C a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (cell_lower_lt_upper a b hab)).trans (cell_union_subset a b hab)

theorem gamma_tsupport_subset lam C a b d (hab : a < b) :
    tsupport (gamma lam C a b d) ⊆ Ioo a b :=
  (LocalizedMomentRepair.repair_tsupport_subset_open _ _ _ _
    (cell_lower_lt_upper a b hab)).trans (cell_union_subset a b hab)

theorem deltaV_eq_zero_of_not_mem lam C a b d (hab : a < b)
    {R} (hR : R ∉ Ioo a b) : deltaV lam C a b d R = 0 := by
  by_contra hn
  exact hR (deltaV_tsupport_subset lam C a b d hab (subset_closure hn))

theorem gamma_eq_zero_of_not_mem lam C a b d (hab : a < b)
    {R} (hR : R ∉ Ioo a b) : gamma lam C a b d R = 0 := by
  by_contra hn
  exact hR (gamma_tsupport_subset lam C a b d hab (subset_closure hn))

theorem angular_moments lam C a b d (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) i :
    (∫ R, R ^ angularPowers lam i * deltaV lam C a b d R) = angularDebt C d i :=
  LocalizedMomentRepair.repair_exact _ _ _ _ (angularPowers_injective lam hlam)
    (cell_positive a b ha hab) (cell_lower_lt_upper a b hab) (cell_separated a b hab) i

theorem axial_moments lam C a b d (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) i :
    (∫ R, R ^ axialPowers lam i * gamma lam C a b d R) = axialDebt C d i :=
  LocalizedMomentRepair.repair_exact _ _ _ _ (axialPowers_injective lam hlam)
    (cell_positive a b ha hab) (cell_lower_lt_upper a b hab) (cell_separated a b hab) i

theorem pressure_weight lam C R (hR : 0 < R) :
    2 * background lam C R / R = (2 * C) * R ^ (-2 - 2 * lam) := by
  rw [(show R ^ (-2 - 2 * lam) = R ^ (-1 - 2 * lam) / R by rw [show -2 - 2 * lam = (-1 - 2 * lam) - 1 by ring, rpow_sub hR, rpow_one]), background]
  ring

theorem angular_weight lam C R (hR : 0 < R) :
    R ^ (2 : ℕ) * background lam C R = C * R ^ (1 - 2 * lam) := by
  rw [(show R ^ (1 - 2 * lam) = R ^ (2 : ℕ) * R ^ (-1 - 2 * lam) by
      rw [show 1 - 2 * lam = (2 : ℝ) + (-1 - 2 * lam) by ring, rpow_add hR]
      norm_num), background]
  ring

theorem axial_weight lam C R (hR : 0 < R) :
    -(R * background lam C R) = (-C) * R ^ (-2 * lam) := by
  rw [(show R ^ (-2 * lam) = R * R ^ (-1 - 2 * lam) by rw [show -2 * lam = (1 : ℝ) + (-1 - 2 * lam) by ring, rpow_add hR, rpow_one]), background]
  ring

/-- The five linear equations (35), retaining the general background fields. -/
def FiveRows (V G : ℝ → ℝ) (d : Debt) (dv ga : ℝ → ℝ) : Prop :=
  (∫ R, R ^ (2 : ℕ) * dv R) = 0 ∧
  (∫ R, R * ga R) = 0 ∧
  (∫ R, (2 * V R / R) * dv R) = -(d 0) ∧
  (∫ R, R ^ (2 : ℕ) * (G R * dv R + V R * ga R)) = -(d 1) ∧
  (∫ R, 2 * R * G R * ga R - R * V R * dv R) = -(d 2)

/-- In particular the concrete unaltered background supports all five rows. -/
theorem five_rows lam C a b d (hlam : 0 < lam) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) :
    FiveRows (background lam C) (fun _ => 0) d
      (deltaV lam C a b d) (gamma lam C a b d) := by
  exact (fun (V G : ℝ → ℝ)
   (hV : ∀ R ∈ Ioo a b, V R = background lam C R)
   (hG : ∀ R ∈ Ioo a b, G R = 0) ↦ show FiveRows V G d (deltaV lam C a b d) (gamma lam C a b d) by
      refine ⟨(show (∫ R, R ^ (2 : ℕ) * deltaV lam C a b d R) = 0 by
          simpa [angularPowers, angularDebt, rpow_natCast] using
            angular_moments lam C a b d hlam ha hab 0),
        (show (∫ R, R * gamma lam C a b d R) = 0 by simpa [axialPowers, axialDebt] using axial_moments lam C a b d hlam ha hab 0), ?_, ?_, ?_⟩
      · rw [← (show (∫ R, (2 * background lam C R / R) * deltaV lam C a b d R) = -(d 0) by
          rw [(show (fun R => (2 * background lam C R / R) * deltaV lam C a b d R) =
              (fun R => (2 * C) * (R ^ (-2 - 2 * lam) * deltaV lam C a b d R)) by
              funext R
              by_cases hR : 0 < R
              · rw [pressure_weight lam C R hR, mul_assoc]
              · have hz := deltaV_eq_zero_of_not_mem lam C a b d hab
                  (show R ∉ Ioo a b from fun h => hR (ha.trans h.1))
                simp [hz, mul_zero]), integral_const_mul]
          have hm := angular_moments lam C a b d hlam ha hab 1
          simp [angularPowers, angularDebt] at hm
          rw [hm]
          field_simp)]
        apply integral_congr_ae
        filter_upwards [] with R
        by_cases hR : R ∈ Ioo a b
        · rw [hV R hR]
        · simp [deltaV_eq_zero_of_not_mem lam C a b d hab hR, mul_zero]
      · rw [← (show (∫ R, (R ^ (2 : ℕ) * background lam C R) * gamma lam C a b d R) = -(d 1) by
          rw [(show (fun R => (R ^ (2 : ℕ) * background lam C R) * gamma lam C a b d R) =
              (fun R => C * (R ^ (1 - 2 * lam) * gamma lam C a b d R)) by
              funext R
              by_cases hR : 0 < R
              · rw [angular_weight lam C R hR, mul_assoc]
              · have hz := gamma_eq_zero_of_not_mem lam C a b d hab
                  (show R ∉ Ioo a b from fun h => hR (ha.trans h.1))
                simp [hz, mul_zero]), integral_const_mul]
          have hm := axial_moments lam C a b d hlam ha hab 1
          simp [axialPowers, axialDebt] at hm
          rw [hm]
          field_simp)]
        apply integral_congr_ae
        filter_upwards [] with R
        by_cases hR : R ∈ Ioo a b
        · rw [hV R hR, hG R hR]
          ring
        · simp [deltaV_eq_zero_of_not_mem lam C a b d hab hR,
            gamma_eq_zero_of_not_mem lam C a b d hab hR, mul_zero, add_zero]
      · rw [← (show (∫ R, -(R * background lam C R) * deltaV lam C a b d R) = -(d 2) by
          rw [(show (fun R => -(R * background lam C R) * deltaV lam C a b d R) =
              (fun R => (-C) * (R ^ (-2 * lam) * deltaV lam C a b d R)) by
              funext R
              by_cases hR : 0 < R
              · rw [axial_weight lam C R hR, mul_assoc]
              · have hz := deltaV_eq_zero_of_not_mem lam C a b d hab
                  (show R ∉ Ioo a b from fun h => hR (ha.trans h.1))
                simp [hz, mul_zero]), integral_const_mul]
          have hm : (∫ R, R ^ (-2 * lam) * deltaV lam C a b d R) = d 2 / C :=
            angular_moments lam C a b d hlam ha hab 2
          rw [hm]
          field_simp)]
        apply integral_congr_ae
        filter_upwards [] with R
        by_cases hR : R ∈ Ioo a b
        · rw [hV R hR, hG R hR]
          ring
        · simp [deltaV_eq_zero_of_not_mem lam C a b d hab hR,
            gamma_eq_zero_of_not_mem lam C a b d hab hR, mul_zero, sub_zero]) _ _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem integrable_power_mul_of_patch (p a b : ℝ) f (ha : 0 < a)
    (hf : Continuous f) (hs : support f ⊆ Ioo a b) :
    Integrable (fun R => R ^ p * f R) := by
  apply (integrableOn_iff_integrable_of_support_subset (show support (fun R => R ^ p * f R) ⊆ Icc a b by
      intro R hR
      exact Ioo_subset_Icc_self (hs (show f R ≠ 0 by intro hz; exact hR (by simp [hz]))))).1
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ hf.continuousOn
  apply continuousOn_id.rpow_const
  intro R hR
  exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hR.1))

section Linearity

def angularDebtLinearMap (C : ℝ) : Debt →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := angularDebt C
  map_add' d e := by
    ext i
    fin_cases i <;> simp [angularDebt, Pi.add_apply] <;> ring
  map_smul' r d := by
    ext i
    fin_cases i <;> simp [angularDebt, Pi.smul_apply, smul_eq_mul] <;> ring

def axialDebtLinearMap (C : ℝ) : Debt →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := axialDebt C
  map_add' d e := by
    ext i
    fin_cases i <;> simp [axialDebt, Pi.add_apply]
    ring
  map_smul' r d := by
    ext i
    fin_cases i <;> simp [axialDebt, Pi.smul_apply, smul_eq_mul]
    ring

/-- The concrete angular correction as a linear map in `(P,Jθ,Jz)`. -/
def deltaVLinearMap (lam C a b : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (LocalizedMomentRepair.repairLinearMap (angularPowers lam) (cellLower a b) (cellUpper a b)).comp
    (angularDebtLinearMap C)

/-- The concrete axial correction as a linear map in `(P,Jθ,Jz)`. -/
def gammaLinearMap (lam C a b : ℝ) : Debt →ₗ[ℝ] (ℝ → ℝ) :=
  (LocalizedMomentRepair.repairLinearMap (axialPowers lam) (cellLower a b) (cellUpper a b)).comp
    (axialDebtLinearMap C)

@[simp] theorem deltaVLinearMap_apply lam C a b d :
    deltaVLinearMap lam C a b d = deltaV lam C a b d := rfl

@[simp] theorem gammaLinearMap_apply lam C a b d :
    gammaLinearMap lam C a b d = gamma lam C a b d := rfl

@[simp] theorem deltaV_zero lam C a b : deltaV lam C a b 0 = 0 :=
  (deltaVLinearMap lam C a b).map_zero

@[simp] theorem gamma_zero lam C a b : gamma lam C a b 0 = 0 :=
  (gammaLinearMap lam C a b).map_zero

end Linearity

section JetBounds

end JetBounds

section SmoothParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth debts give joint smoothness of a fixed localized repair in the
parameter and spatial variables. This uses the actual finite coordinate family. -/
theorem repair_joint_contDiffOn {n} a l u {S}
    {d : E → Fin n → ℝ} (hd : ContDiffOn ℝ ∞ d S) :
    ContDiffOn ℝ ∞ (fun z => LocalizedMomentRepair.repair a l u (d z.1) z.2)
      (S ×ˢ univ) := by
  rw [(show (fun z => LocalizedMomentRepair.repair a l u (d z.1) z.2) =
      (fun z : E × ℝ => ∑ j, d z.1 j *
        LocalizedMomentRepair.repair a l u (Pi.single j 1) z.2) by
      funext z
      exact congrFun (LocalizedMomentRepair.repair_eq_sum_coordinate a l u (d z.1)) z.2)]
  apply ContDiffOn.sum
  intro j _
  exact ((contDiffOn_pi.1 hd j).comp contDiffOn_fst (fun _ hz => hz.1)).mul
    ((LocalizedMomentRepair.repair_contDiff a l u (Pi.single j 1)).comp contDiff_snd).contDiffOn

theorem angularDebt_contDiffOn {S} {C} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => angularDebt (C p) (d p)) S := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun p => -(d p 0) / (2 * C p)) S
    exact (contDiffOn_pi.1 hd 0).neg.div (contDiffOn_const.mul hC)
      (fun p hp => mul_ne_zero (by norm_num) (hCn p hp))
  · change ContDiffOn ℝ ∞ (fun p => d p 2 / C p) S
    exact (contDiffOn_pi.1 hd 2).div hC hCn

theorem axialDebt_contDiffOn {S} {C} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => axialDebt (C p) (d p)) S := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun p => -(d p 1) / C p) S
    exact (contDiffOn_pi.1 hd 1).neg.div hC hCn

/-- Joint smoothness in every auxiliary parameter and the radial coordinate,
for any smooth nonvanishing amplitude and smooth debt vector. -/
theorem deltaV_joint_contDiffOn lam a b {S} {C} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => deltaV lam (C z.1) a b (d z.1) z.2)
      (S ×ˢ univ) :=
  repair_joint_contDiffOn (E := E) (n := 3)
    (angularPowers lam) (cellLower a b) (cellUpper a b)
    (S := S) (d := fun p => angularDebt (C p) (d p))
    (angularDebt_contDiffOn (E := E) (S := S) (C := C) (d := d) hC hd hCn)

theorem gamma_joint_contDiffOn lam a b {S} {C} {d : E → Debt}
    (hC : ContDiffOn ℝ ∞ C S) (hd : ContDiffOn ℝ ∞ d S)
    (hCn : ∀ p ∈ S, C p ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => gamma lam (C z.1) a b (d z.1) z.2)
      (S ×ˢ univ) :=
  repair_joint_contDiffOn (E := E) (n := 2)
    (axialPowers lam) (cellLower a b) (cellUpper a b)
    (S := S) (d := fun p => axialDebt (C p) (d p))
    (axialDebt_contDiffOn (E := E) (S := S) (C := C) (d := d) hC hd hCn)

end SmoothParameters

end NavierStokes.FiveRowRank
