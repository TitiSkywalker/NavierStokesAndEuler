module

public import Euler.MeanSolenoidalSpace
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-! Continuous matrix fields act as genuine bounded operators on ordinary R³ L². -/

noncomputable section

namespace EulerMeanCoefficients

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal EulerLiftedPressure
open scoped NNReal BoundedContinuousFunction

abbrev Field := Space →ᵇ (Space →L[ℝ] Space)

def multiplier (A : Field) : L2 →L[ℝ] L2 :=
  coefficientOperator A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

theorem multiplier_ae A u :
    multiplier A u =ᵐ[volume] fun x => A x (u x) :=
  coefficientOperator_ae A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm u

theorem multiplier_norm_le A : ‖multiplier A‖ ≤ ‖A‖ :=
  coefficientOperator_norm_le A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

theorem multiplier_add A B : multiplier (A+B) = multiplier A + multiplier B := by aesop

theorem multiplier_smul (c : ℝ) A : multiplier (c • A) = c • multiplier A := by aesop

def multiplierLinear : Field →ₗ[ℝ] (L2 →L[ℝ] L2) where
  toFun := multiplier
  map_add' := multiplier_add
  map_smul' := multiplier_smul

/-- Uniform coefficient convergence implies operator-norm convergence by this CLM. -/
def multiplierMap : Field →L[ℝ] (L2 →L[ℝ] L2) where
  toLinearMap := multiplierLinear
  cont := AddMonoidHomClass.continuous_of_bound multiplierLinear 1 (fun A => by
    change ‖multiplier A‖ ≤ 1 * ‖A‖
    simpa [one_mul] using multiplier_norm_le A)

@[simp] theorem multiplierMap_apply A : multiplierMap A = multiplier A := rfl

theorem multiplier_inverse A B (hAB : ∀ x v, A x (B x v) = v) u :
    multiplier A (multiplier B u) = u := by
  apply Lp.ext
  filter_upwards [multiplier_ae A (multiplier B u), multiplier_ae B u] with x ha hb
  rw [ha, hb, hAB]

theorem multiplier_adjoint A B (hB : ∀ x, B x = (A x).adjoint) :
    multiplier B = (multiplier A).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae B u, multiplier_ae A v] with x hb ha
  simp only [hb, ha, hB, ContinuousLinearMap.adjoint_inner_left]

theorem multiplier_eq_coefficientOperator A (C : ℝ≥0)
    (hC : ∀ x, ‖A x‖ ≤ C) :
    multiplier A = coefficientOperator A A.continuous.aestronglyMeasurable C hC := by aesop

theorem multiplier_quadratic_upper A K
    (hA : ∀ x v, ⟪A x v, v⟫_ℝ ≤ K * ‖v‖^2) u :
    ⟪multiplier A u, u⟫_ℝ ≤ K * ‖u‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (multiplier A u) u)
    ((L2.integrable_inner u u).const_mul K)
  filter_upwards [multiplier_ae A u] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  exact hA x (u x)

end EulerMeanCoefficients
