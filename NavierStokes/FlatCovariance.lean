module

public import NavierStokes.FlatCutoff
public import NavierStokes.Covariance
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

/-!
# Covariance amplitudes across an exponential-flat edge

The normalized matrix and target are actual smooth functions with an explicit
strict cone. Columns are then multiplied by `edge κᵢ`, and the target by
`edge σ`. Exact inverse and square-root identities exhibit a positive remaining
exponential whenever `κᵢ < σ`; in particular the squared-factor convention
`κᵢ = 2 λᵢ` is covered by `λᵢ < σ / 2`.

The coefficient quotients are proved smooth from these formulas. Their
smoothness across the singular matrix at the edge is not assumed.
-/

noncomputable section

namespace NavierStokes.FlatCovariance

open Matrix Set
open SmoothCovariance (Mat2 Vec2)
open FlatCutoff (edge)
open scoped ContDiff Topology

/-- Multiplication of column `j` by its scalar factor `c j`. -/
def columns (G : Mat2) (c : Vec2) : Mat2 := fun i j => c j * G i j

def scaledTarget (r : ℝ) (T : Vec2) : Vec2 := fun i => r * T i

/-- The actual edge-degenerate covariance matrix. -/
def edgeMatrix (κ : Vec2) (G : ℝ → Mat2) (x : ℝ) : Mat2 :=
  columns (G x) (fun j => edge (κ j) x)

def edgeTarget (σ : ℝ) (T : ℝ → Vec2) (x : ℝ) : Vec2 :=
  scaledTarget (edge σ x) (T x)

/-- The actual matrix-inverse solve, also defined at the zero edge. -/
def inverseCoefficients (σ : ℝ) (κ : Vec2) (G : ℝ → Mat2) (T : ℝ → Vec2)
    (x : ℝ) : Vec2 :=
  (edgeMatrix κ G x)⁻¹.mulVec (edgeTarget σ T x)

def primaryAmplitude (σ : ℝ) (κ : Vec2) (G : ℝ → Mat2) (T : ℝ → Vec2)
    (x : ℝ) : Vec2 :=
  fun i => Real.sqrt (inverseCoefficients σ κ G T x i)

/-- The signed covariance update divides by the fixed positive primary. -/
def signedAmplitude (σ τ : ℝ) (κ : Vec2) (G : ℝ → Mat2)
    (T R : ℝ → Vec2) (x : ℝ) : Vec2 :=
  fun i => inverseCoefficients τ κ G R x i / (2 * primaryAmplitude σ κ G T x i)

theorem determinant_columns G c :
    (columns G c).det = c 0 * c 1 * G.det := by grind [det_fin_two, columns]

theorem columns_det_ne_zero {G} {c}
    (hG : G.det ≠ 0) (hc : ∀ i, c i ≠ 0) : (columns G c).det ≠ 0 := by grind [determinant_columns, mul_ne_zero]

/-- Cramer's formula records the exact effect of individual column factors. -/
theorem weights_columns G c T r
    (hG : G.det ≠ 0) (hc : ∀ i, c i ≠ 0) i :
    SmoothCovariance.weights (columns G c) (scaledTarget r T) i =
      (r / c i) * SmoothCovariance.weights G T i := by
  have hc0 := hc 0
  have hc1 := hc 1
  fin_cases i <;>
    simp [SmoothCovariance.weights, determinant_columns,
      SmoothCovariance.cramerNumerator, columns, scaledTarget,
      cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    field_simp

theorem edgeMatrix_det_ne_zero {κ} {G} {x}
    (hG : (G x).det ≠ 0) (hx : 0 < x) : (edgeMatrix κ G x).det ≠ 0 :=
  columns_det_ne_zero hG (fun i => ne_of_gt (FlatCutoff.edge_pos (κ i) hx))

theorem inverseCoefficients_of_nonpos σ κ
    G T {x} (hx : x ≤ 0) :
    inverseCoefficients σ κ G T x = 0 := by
  simp [inverseCoefficients, (show edgeTarget σ T x = 0 by
      ext i
      simp [edgeTarget, scaledTarget, FlatCutoff.edge_of_nonpos σ hx])]

theorem inverseCoefficients_pos {σ} {κ}
    {G} {T} {x}
    (hcone : SmoothCovariance.StrictCone (G x) (T x)) (hx : 0 < x) i :
    0 < inverseCoefficients σ κ G T x i := by
  rw [(fun σ κ
      G T {x : ℝ} (hG : (G x).det ≠ 0) i ↦ show inverseCoefficients σ κ G T x i =
        edge (σ - κ i) x * SmoothCovariance.weights (G x) (T x) i by
      by_cases hx : x ≤ 0
      · simp [inverseCoefficients_of_nonpos σ κ G T hx,
          FlatCutoff.edge_of_nonpos (σ - κ i) hx]
      · have hp : 0 < x := lt_of_not_ge hx
        change ((edgeMatrix κ G x)⁻¹.mulVec (edgeTarget σ T x)) i = _
        rw [(SmoothCovariance.inverse_formula (edgeMatrix κ G x) (edgeTarget σ T x)
            (edgeMatrix_det_ne_zero hG hp))]
        dsimp [edgeMatrix, edgeTarget]
        rw [weights_columns (G x) (fun j => edge (κ j) x) (T x) (edge σ x) hG
          (fun j => ne_of_gt (FlatCutoff.edge_pos (κ j) hp)) i]
        rw [congrFun (FlatCutoff.edge_div_edge σ (κ i)) x]) σ κ G T hcone.det_ne_zero i]
  exact mul_pos (FlatCutoff.edge_pos _ hx) (hcone.weights_pos i)

theorem primaryAmplitude_pos {σ} {κ}
    {G} {T} {x}
    (hcone : SmoothCovariance.StrictCone (G x) (T x)) (hx : 0 < x) i :
    0 < primaryAmplitude σ κ G T x i := Real.sqrt_pos.2 (inverseCoefficients_pos hcone hx i)

/-- Exact two-sided cross covariance of the primary and signed increment. -/
theorem signed_cross_reconstruct {σ τ} {κ}
    {G} {T R} {x}
    (hcone : SmoothCovariance.StrictCone (G x) (T x)) :
    (edgeMatrix κ G x).mulVec
        (fun i => 2 * primaryAmplitude σ κ G T x i * signedAmplitude σ τ κ G T R x i) =
      edgeTarget τ R x := by
  rw [(show (fun i => 2 * primaryAmplitude σ κ G T x i * signedAmplitude σ τ κ G T R x i) =
        inverseCoefficients τ κ G R x by
      funext i
      by_cases hx : x ≤ 0
      · simp [inverseCoefficients_of_nonpos τ κ G R hx, primaryAmplitude, inverseCoefficients_of_nonpos σ κ G T hx, inverseCoefficients_of_nonpos]
      · have ha : primaryAmplitude σ κ G T x i ≠ 0 :=
          ne_of_gt (primaryAmplitude_pos hcone (lt_of_not_ge hx) i)
        unfold signedAmplitude
        field_simp)]
  exact (fun σ κ
      G T {x : ℝ} (hG : (G x).det ≠ 0) ↦ show (edgeMatrix κ G x).mulVec (inverseCoefficients σ κ G T x) = edgeTarget σ T x by
      by_cases hx : x ≤ 0
      · rw [inverseCoefficients_of_nonpos σ κ G T hx, mulVec_zero]
        ext i
        simp [edgeTarget, scaledTarget, FlatCutoff.edge_of_nonpos σ hx]
      · have hp : 0 < x := lt_of_not_ge hx
        unfold inverseCoefficients
        rw [mulVec_mulVec,
          mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (edgeMatrix_det_ne_zero hG hp)),
          one_mulVec]) τ κ G R hcone.det_ne_zero

section Smooth

variable {s : Set ℝ} {σ τ : ℝ} {κ : Vec2}
variable {G : ℝ → Mat2} {T R : ℝ → Vec2}

end Smooth

section GlobalFlatness

variable {σ τ : ℝ} {κ : Vec2} {G : ℝ → Mat2} {T R : ℝ → Vec2}

end GlobalFlatness

section ParameterFamilies

variable {E : Type*}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

end ParameterFamilies

end NavierStokes.FlatCovariance
