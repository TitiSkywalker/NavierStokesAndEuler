module

public import NavierStokes.WeightedClasses
public import NavierStokes.WeightedQuotients
public import NavierStokes.PartitionedCovariance
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
public import NavierStokes.FlatCovariance

@[expose] public section

/-!
# Signed covariance updates with the constructed primary waves

The signed solve uses the existing primary square roots, pulse columns,
physical masks, covering powers, and angular phases.  Distinct labels are
separated by the constructed padded slots.  A signed square is retained as
a separate term; it is not included in the linear covariance identity.
-/

noncomputable section

namespace NavierStokes.SignedCovariance

open Set Function Filter MeasureTheory Matrix
open PartitionedCovariance
open scoped BigOperators Topology ContDiff

abbrev Vec2 := Fin 2 → ℝ
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Plane := TorusInverse.Plane

/-- The numerator is the actual inverse-matrix solve. -/
noncomputable def increment (H : Mat2) (T R : Vec2) (j : Fin 2) : ℝ :=
  (H⁻¹.mulVec R) j / (2 * SmoothCovariance.amplitudes H T j)

theorem edge_zero_one : FlatCutoff.edge 0 1 = 1 := by
  rw [FlatCutoff.edge_of_pos 0 (by norm_num : (0 : ℝ) < 1)]
  norm_num

theorem edge_matrix_zero (H : Mat2) :
    FlatCovariance.edgeMatrix 0 (fun _ => H) 1 = H := by
  ext i j
  simp [FlatCovariance.edgeMatrix, FlatCovariance.columns, edge_zero_one]

theorem edge_target_zero (R : Vec2) :
    FlatCovariance.edgeTarget 0 (fun _ => R) 1 = R := by
  ext i
  simp [FlatCovariance.edgeTarget, FlatCovariance.scaledTarget, edge_zero_one]

/-- The scalar solve is the already proved flat-edge solve at unit edge weight. -/
theorem increment_eq_flat (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) :
    increment H T R = FlatCovariance.signedAmplitude 0 0 0
      (fun _ => H) (fun _ => T) (fun _ => R) 1 := by
  funext j
  simp only [FlatCovariance.signedAmplitude, FlatCovariance.primaryAmplitude,
    FlatCovariance.inverseCoefficients, edge_matrix_zero, edge_target_zero]
  rw [SmoothCovariance.inverse_formula H T hcone.det_ne_zero]
  rfl

/-- Exact two-sided covariance, reusing `FlatCovariance.signed_cross_reconstruct`. -/
theorem cross_reconstruct (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) :
    H.mulVec (fun j => 2 * SmoothCovariance.amplitudes H T j * increment H T R j) = R := by
  have he := FlatCovariance.signed_cross_reconstruct
    (σ := 0) (τ := 0) (κ := 0) (G := fun _ => H) (T := fun _ => T)
    (R := fun _ => R) (x := 1) hcone
  rw [← increment_eq_flat H T R hcone] at he
  simp only [FlatCovariance.primaryAmplitude, FlatCovariance.inverseCoefficients,
    edge_matrix_zero, edge_target_zero] at he
  rw [SmoothCovariance.inverse_formula H T hcone.det_ne_zero] at he
  exact he

/-! ## A bilinear average of the actual waves -/

/-! ## The same physical masks, slots, and phases for arbitrary coefficients -/

theorem cross_reconstruct_component (H : Mat2) (T R : Vec2)
    (hcone : SmoothCovariance.StrictCone H T) (i : Fin 2) :
    2 * (H.mulVec (fun j => SmoothCovariance.amplitudes H T j * increment H T R j)) i = R i := by
  have hc := congrFun (cross_reconstruct H T R hcone) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc ⊢
  calc
    _ = H i 0 * (2 * SmoothCovariance.amplitudes H T 0 * increment H T R 0) +
      H i 1 * (2 * SmoothCovariance.amplitudes H T 1 * increment H T R 1) := by ring
    _ = _ := hc

/-! ## The physical signed target -/

/-! ## Uniform weighted jets from input classes and a primary lower bound -/

open WeightedClasses

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def signedJetCost (j : ℕ) : ℝ :=
  WeightedQuotients.chooseSum j * WeightedQuotients.orderBound (-(1 / 2 : ℝ)) j / 2

noncomputable def prefixJetCost (m : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (m + 1), |signedJetCost j|

theorem prefixJetCost_pos (m : ℕ) : 0 < prefixJetCost m := by
  have hs := Finset.sum_nonneg (s := Finset.range (m + 1)) (fun j _ => abs_nonneg (signedJetCost j))
  dsimp [prefixJetCost]
  linarith

theorem signedJetCost_le {j m : ℕ} (hj : j ≤ m) : signedJetCost j ≤ prefixJetCost m := by
  have hs := Finset.single_le_sum (f := fun j => |signedJetCost j|)
    (fun k _ => abs_nonneg (signedJetCost k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (le_abs_self _).trans (hs.trans (by dsimp [prefixJetCost]; linarith))

end Weighted

/-! ## A quantitative bound for the complete assembled signed square -/

/-! ## Smooth edge extension of the actual inverse amplitudes -/

section Edge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Edge

end NavierStokes.SignedCovariance
