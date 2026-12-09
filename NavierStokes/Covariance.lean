module

public import Aesop.BuiltinRules
public import Batteries.Logic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.FunLike.Equiv
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Bound
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
open Real

@[expose] public section

/-!
# Two signed covariance slots

The finite-dimensional algebra underlying Lemma 8.7 and equation (29) of the
candidate manuscript. In the orthonormal `(N,K)` coordinates, the two normalized
columns are `(-a,-b)` and `(-a,b)`, with positive column scales. A target `(-m,t)`
lies strictly between them precisely when `|a*t| < b*m`.

The actual integrated columns in the manuscript include approximation errors.
This file does not identify those columns with the exact model, or prove the
Gaussian, parameter-derivative, or flat-edge estimates.
-/

noncomputable section

namespace NavierStokes.Covariance

open Matrix

/-- The two columns, with their individual positive size factors. -/
def signedMatrix (a b scaleMinus scalePlus : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a * scaleMinus, -a * scalePlus;
     -b * scaleMinus,  b * scalePlus]

/-- The stress target in normal and transverse coordinates. -/
def target (m t : ℝ) : Fin 2 → ℝ := ![-m, t]

/-- Explicit squared amplitudes for the two signed slots. -/
def coefficients (a b scaleMinus scalePlus m t : ℝ) : Fin 2 → ℝ :=
  ![(b * m - a * t) / (2 * a * b * scaleMinus),
    (b * m + a * t) / (2 * a * b * scalePlus)]

theorem determinant_neg {a b scaleMinus scalePlus}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus).det < 0 := by
  rw [(fun (a b scaleMinus scalePlus : ℝ) ↦ show (signedMatrix a b scaleMinus scalePlus).det =
        -(2 * a * b * scaleMinus * scalePlus) by
      simp [signedMatrix]
      ring)]
  have : 0 < 2 * a * b * scaleMinus * scalePlus := by positivity
  linarith

theorem determinant_ne_zero {a b scaleMinus scalePlus}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus).det ≠ 0 := by grind [ne_of_lt, determinant_neg]

/-- The explicit coefficients solve the two covariance equations exactly. -/
theorem reconstruct {a b scaleMinus scalePlus} m t
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hMinus : scaleMinus ≠ 0) (hPlus : scalePlus ≠ 0) :
    (signedMatrix a b scaleMinus scalePlus).mulVec
      (coefficients a b scaleMinus scalePlus m t) = target m t := by
  ext i
  fin_cases i <;>
    simp [signedMatrix, coefficients, target, mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Thus the explicit formula is the matrix inverse applied to the stress. -/
theorem inverse_formula {a b scaleMinus scalePlus} m t
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus) :
    (signedMatrix a b scaleMinus scalePlus)⁻¹.mulVec (target m t) =
      coefficients a b scaleMinus scalePlus m t := by
  rw [← reconstruct m t (ne_of_gt ha) (ne_of_gt hb)
    (ne_of_gt hMinus) (ne_of_gt hPlus)]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (determinant_ne_zero ha hb hMinus hPlus) : IsUnit (signedMatrix a b scaleMinus scalePlus).det), one_mulVec]

/-- A strict geometric cone condition makes both squared amplitudes positive. -/
theorem coefficients_pos {a b scaleMinus scalePlus m t}
    (ha : 0 < a) (hb : 0 < b)
    (hMinus : 0 < scaleMinus) (hPlus : 0 < scalePlus)
    (hcone : |a * t| < b * m) :
    ∀ i, 0 < coefficients a b scaleMinus scalePlus m t i := by
  have hc := abs_lt.1 hcone
  intro i
  fin_cases i
  · change 0 < (b * m - a * t) / (2 * a * b * scaleMinus)
    exact div_pos (by linarith) (by positivity)
  · change 0 < (b * m + a * t) / (2 * a * b * scalePlus)
    exact div_pos (by linarith) (by positivity)

/-- Positive normal magnitude in the manuscript's signed directions. -/
def normalMagnitude (c u : ℝ) : ℝ := -c * sqrt (1 + u ^ 2)

theorem normalMagnitude_pos {c u} (hc : c < 0) : 0 < normalMagnitude c u := by
  unfold normalMagnitude
  exact mul_pos (neg_pos.2 hc) (sqrt_pos.2 (by linarith [sq_nonneg u]))

/-- The manuscript's strict ratio choice for `u_*` implies the exact cone test. -/
theorem cone_of_ratio {c u m t} (hm : 0 < m)
    (hratio : |c * t / m| < u / sqrt (1 + u ^ 2)) :
    |normalMagnitude c u * t| < u * m := by
  have hs : 0 < sqrt (1 + u ^ 2) :=
    sqrt_pos.2 (by linarith [sq_nonneg u])
  have hr : |c * t| / m < u / sqrt (1 + u ^ 2) := by
    simpa [abs_div, abs_of_pos hm] using hratio
  have hA : |c * t| * sqrt (1 + u ^ 2) < u * m :=
    (div_lt_div_iff₀ hm hs).1 hr
  calc
    |normalMagnitude c u * t| = |c * t| * sqrt (1 + u ^ 2) := by
      rw [show normalMagnitude c u * t = -(c * t) * sqrt (1 + u ^ 2) by
        unfold normalMagnitude
        ring]
      rw [abs_mul, abs_neg, abs_of_pos hs]
    _ < u * m := hA

end NavierStokes.Covariance

end
end

-- merged from NavierStokes/SmoothCovariance.lean
section
@[expose] public section

/-!
# Smooth positive covariance solves

For an actual real two-by-two matrix and target, the signed areas in Cramer's
rule give an explicit strict cone. On that cone, the inverse solution and its
positive square roots depend smoothly on smooth input data. A compact family
has a uniform positive lower bound and a uniform tolerance for perturbing both
the matrix and the target.

No assertion here supplies smoothness or error estimates for the manuscript's
integrated columns. No assertion concerns extension through a zero-amplitude
edge, where the strict cone hypotheses fail.
-/

noncomputable section

namespace NavierStokes.SmoothCovariance

open Matrix Set
open scoped ContDiff Topology

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec2 := Fin 2 → ℝ

/- The entrywise sup norm makes all metric assertions below unambiguous. -/
local instance : NormedAddCommGroup Mat2 :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → ℝ))

local instance : NormedSpace ℝ Mat2 :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℝ))

abbrev Datum := Mat2 × Vec2

/-- Oriented areas obtained by replacing each column by the target. -/
def cramerNumerator (H : Mat2) (T : Vec2) : Vec2 :=
  ![T 0 * H 1 1 - H 0 1 * T 1, H 0 0 * T 1 - T 0 * H 1 0]

/-- Cramer's explicit formula, including Lean's total division convention. -/
def weights (H : Mat2) (T : Vec2) : Vec2 :=
  fun i => cramerNumerator H T i / H.det

/-- Both target-column oriented areas have the same nonzero orientation as
the two original columns. The definition uses only polynomial inequalities. -/
def StrictCone (H : Mat2) (T : Vec2) : Prop :=
  0 < cramerNumerator H T 0 * H.det ∧
  0 < cramerNumerator H T 1 * H.det

def amplitudes (H : Mat2) (T : Vec2) : Vec2 :=
  fun i => sqrt (weights H T i)

theorem StrictCone.det_ne_zero {H} {T} (h : StrictCone H T) :
    H.det ≠ 0 :=
  (mul_ne_zero_iff.1 (ne_of_gt h.1)).2

theorem weights_pos_iff H T :
    (∀ i, 0 < weights H T i) ↔ StrictCone H T := by
  constructor
  · intro h
    exact ⟨mul_pos_iff.2 (div_pos_iff.1 (h 0)),
      mul_pos_iff.2 (div_pos_iff.1 (h 1))⟩
  · intro h i
    fin_cases i
    · exact div_pos_iff.2 (mul_pos_iff.1 h.1)
    · exact div_pos_iff.2 (mul_pos_iff.1 h.2)

theorem StrictCone.weights_pos {H} {T} (h : StrictCone H T) i :
    0 < weights H T i :=
  (weights_pos_iff H T).2 h i

attribute [local simp] cramerNumerator

theorem reconstruct (H : Mat2) T (hdet : H.det ≠ 0) :
    H.mulVec (weights H T) = T := by
  rw [(show weights H T = H.det⁻¹ • cramerNumerator H T by
      funext i
      simp [weights, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring), mulVec_smul, (show H.mulVec (cramerNumerator H T) = H.det • T by
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two,
          det_fin_two] <;> ring), smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem inverse_formula H T (hdet : H.det ≠ 0) :
    H⁻¹.mulVec T = weights H T := by grind [reconstruct H T hdet, mulVec_mulVec, nonsing_inv_mul H (isUnit_iff_ne_zero.2 hdet), one_mulVec, nonsing_inv_mul, isUnit_iff_ne_zero]

theorem StrictCone.amplitudes_pos {H} {T}
    (h : StrictCone H T) i : 0 < amplitudes H T i :=
  sqrt_pos.2 (h.weights_pos i)

theorem reconstruct_amplitudes {H} {T} (h : StrictCone H T) :
    H.mulVec (amplitudes H T · ^ 2) = T := by
  rw [(show (amplitudes H T · ^ 2) = weights H T by
      funext i
      exact sq_sqrt (le_of_lt (h.weights_pos i)))]
  exact reconstruct H T h.det_ne_zero

/-- Agreement with the earlier exact signed-column formula. -/
theorem weights_signed_model {a b sm sp} m t
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < sm) (hp : 0 < sp) :
    weights (Covariance.signedMatrix a b sm sp) (Covariance.target m t) =
      Covariance.coefficients a b sm sp m t := by
  rw [← inverse_formula _ _ (Covariance.determinant_ne_zero ha hb hm hp)]
  exact Covariance.inverse_formula m t ha hb hm hp

theorem signed_model_strictCone {a b sm sp m t}
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < sm) (hp : 0 < sp)
    (hcone : |a * t| < b * m) :
    StrictCone (Covariance.signedMatrix a b sm sp) (Covariance.target m t) := by
  apply (weights_pos_iff _ _).1
  rw [weights_signed_model m t ha hb hm hp]
  exact Covariance.coefficients_pos ha hb hm hp hcone

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} {H : E → Mat2} {T : E → Vec2}

end Smooth

section Compact

variable {X : Type*} [TopologicalSpace X]
variable {K : Set X} {H : X → Mat2} {T : X → Vec2}

theorem continuousOn_determinant
    (hH : ∀ i j, ContinuousOn (H · i j) K) :
    ContinuousOn (fun x => (H x).det) K := by
  simpa [Pi.mul_apply, Pi.sub_apply, det_fin_two] using
    ((hH 0 0).fun_mul (hH 1 1)).fun_sub ((hH 0 1).fun_mul (hH 1 0))

theorem continuousOn_numerator
    (hH : ∀ i j, ContinuousOn (H · i j) K)
    (hT : ∀ i, ContinuousOn (T · i) K) i :
    ContinuousOn (fun x => cramerNumerator (H x) (T x) i) K := by
  fin_cases i
  · simpa [Pi.sub_apply] using ((hT 0).fun_mul (hH 1 1)).fun_sub ((hH 0 1).fun_mul (hT 1))
  · simpa [Pi.mul_apply, Pi.sub_apply] using ((hH 0 0).fun_mul (hT 1)).fun_sub ((hT 0).fun_mul (hH 1 0))

/-- Compactness supplies an actual common lower bound for the determinant
magnitude and both solution coordinates, including an empty parameter set. -/
theorem compact_uniform_positive (hK : IsCompact K)
    (hH : ∀ i j, ContinuousOn (H · i j) K)
    (hT : ∀ i, ContinuousOn (T · i) K)
    (hcone : ∀ x ∈ K, StrictCone (H x) (T x)) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ K,
      δ ≤ |(H x).det| ∧ ∀ i, δ ≤ weights (H x) (T x) i := by
  have hw := (fun (hH : ∀ i j, ContinuousOn (H · i j) K)
      (hT : ∀ i, ContinuousOn (T · i) K)
      hdet i ↦ ((continuousOn_numerator hH hT i).div (continuousOn_determinant hH) hdet : ContinuousOn (fun x => weights (H x) (T x) i) K)) hH hT (fun x hx => (hcone x hx).det_ne_zero)
  let margin : X → ℝ := fun x => min |(H x).det|
    (min (weights (H x) (T x) 0) (weights (H x) (T x) 1))
  obtain ⟨δ, hδ, hbound⟩ := hK.exists_forall_le' (continuous_min.comp_continuousOn ((continuousOn_determinant hH).abs.prodMk
      (continuous_min.comp_continuousOn ((hw 0).prodMk (hw 1)))) : ContinuousOn margin K) (show ∀ x ∈ K, 0 < margin x by
      intro x hx
      exact lt_min (abs_pos.2 ((hcone x hx).det_ne_zero))
        (lt_min ((hcone x hx).weights_pos 0) ((hcone x hx).weights_pos 1)))
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  refine ⟨(hbound x hx).trans (min_le_left _ _), ?_⟩
  intro i
  fin_cases i
  · exact (hbound x hx).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (hbound x hx).trans ((min_le_right _ _).trans (min_le_right _ _))

end Compact

/-- The strict area inequalities define an open set of matrix-target pairs. -/
def strictConeRegion : Set Datum := {z | StrictCone z.1 z.2}

/-- A single positive perturbation radius works for every datum in a compact
subset of the strict cone. The perturbed data may be arbitrary actual matrices. -/
theorem compact_perturbation_stability {S} (hS : IsCompact S)
    (hcone : S ⊆ strictConeRegion) :
    ∃ ρ, 0 < ρ ∧ ∀ z ∈ S, ∀ z',
      dist z' z ≤ ρ → StrictCone z'.1 z'.2 := by
  obtain ⟨ρ, hρ, hB⟩ :=
    hS.exists_cthickening_subset_open (show IsOpen strictConeRegion by
        have hH : ∀ i j, Continuous (fun z : Datum => z.1 i j) := fun i j =>
          (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
        have hd : Continuous (fun z : Datum => z.1.det) := continuousOn_univ.1
            (continuousOn_determinant (fun i j => (hH i j).continuousOn))
        have hn : ∀ i, Continuous (fun z : Datum => cramerNumerator z.1 z.2 i) := by
          intro i
          exact continuousOn_univ.1 (continuousOn_numerator
            (fun i j => (hH i j).continuousOn) (fun i => ((fun i =>
                (continuous_apply i).comp continuous_snd : ∀ i, Continuous (fun z => z.2 i)) i).continuousOn) i)
        exact (isOpen_lt continuous_const ((hn 0).fun_mul hd)).inter
          (isOpen_lt continuous_const ((hn 1).fun_mul hd))) hcone
  exact ⟨ρ, hρ, fun z hz z' hA =>
    hB (Metric.mem_cthickening_of_dist_le z' z ρ S hz hA)⟩

end NavierStokes.SmoothCovariance

end
