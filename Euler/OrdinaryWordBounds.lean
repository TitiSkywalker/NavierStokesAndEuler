module

public import Euler.OrdinarySobolevL4
public import Euler.OrdinarySmoothWords
public import Euler.GevreyProductLp
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Fixed finite-order bounds for genuine ordinary L² derivative words. -/

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerParameterWordGevrey EulerGevreyProductLp
  EulerSobolev EulerSmoothSobolev Finset
open scoped ContDiff ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jet_norm_le_word_sum (A : SmoothL2Field V) n :
    ‖A.jetLp n‖ ≤ ∑ w : Fin n → Fin 3, ‖(wordField A w).toLp‖ := by
  let H : (Fin n → Fin 3) → Space → ℝ := fun w x => ‖(wordField A w).field x‖
  have h := (finite_domination (volume : Measure Space) univ (iteratedFDeriv ℝ n A.field)
    (A.integrable n).aestronglyMeasurable H (fun w _ => (wordField A w).memLp.norm) ?_).2
  · grind [norm_jetLp, field_norm, eLpNorm_norm]
  · intro x
    simpa [H,wordField_field,wordDerivative,axis] using (EulerSobolevDerivativeNorm.multilinear_norm_le_coordinate_sum 3 n
        (iteratedFDeriv ℝ n A.field x))

theorem wordBound_mono {s r} {M} {A : SmoothL2Field V}
    (h : WordBound s M A) (hrs : r ≤ s) : WordBound r M A :=
  fun n hn w => h n (hn.trans hrs) w

theorem wordBound_nonneg {s} {M} {A : SmoothL2Field V}
    (h : WordBound s M A) : 0 ≤ M :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le s) Fin.elim0)

theorem wordBound_jet_norm {s n} {M} {A : SmoothL2Field V}
    (h : WordBound s M A) (hn : n ≤ s) : ‖A.jetLp n‖ ≤ (3 : ℝ)^n*M := by
  apply (jet_norm_le_word_sum A n).trans
  calc
    _ ≤ ∑ _w, M := sum_le_sum (fun w _ => h n hn w)
    _ = _ := by simp

theorem wordBound_toLp {s} {M} {A : SmoothL2Field V}
    (h : WordBound s M A) : ‖A.toLp‖ ≤ M :=
  h 0 (Nat.zero_le s) Fin.elim0

theorem wordBound_derivative {s} {M} {A : SmoothL2Field V}
    (h : WordBound s M A) (hs : 1 ≤ s) : ‖A.derivative.toLp‖ ≤ 3*M := by
  simpa [← norm_jetLp_zero A.derivative,norm_derivative_jetLp,pow_one] using (wordBound_jet_norm h hs)

theorem wordBound_map {s} {M} {A}
    (h : WordBound s M A) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    WordBound s M (mapField L A) := by
  intro n hn w
  rw [wordField_map]
  exact (mapField_norm_le L _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa [one_mul] using h n hn w))

theorem field_lpNorm (A : SmoothL2Field V) : lpNorm A.field 2 volume = ‖A.toLp‖ := by
  rw [field_norm,toReal_eLpNorm A.memLp.aestronglyMeasurable]

theorem real_pointwise_H2 (A : SmoothL2Field Space) x :
    ‖A.field x‖ ≤ smoothEmbeddingConstant*(∑ j ∈ range 3, ‖A.jetLp j‖) := by
  have hb := smooth_pointwise_le_H2 (complexify 3 ∘ A.field)
    ((complexify 3).contDiff.comp A.smooth)
    (fun j _ => complexification_tensor_memLp 3 j A.field A.smooth (A.integrable j)) x
  rw [Function.comp_apply,(complexify 3).norm_map,
    complexification_sobolevNorm 3 2 A.field A.smooth] at hb
  simpa [realTensorSobolevNorm,norm_jetLp] using hb

theorem wordBound_pointwise {M} {A : SmoothL2Field Space}
    (h : WordBound 2 M A) x : ‖A.field x‖ ≤ (13*smoothEmbeddingConstant)*M := by
  apply (real_pointwise_H2 A x).trans
  exact (mul_le_mul_of_nonneg_left (show (∑ j ∈ range 3, ‖A.jetLp j‖) ≤ 13*M by
      calc
        _ ≤ ∑ j ∈ range 3, (3 : ℝ)^j*M := sum_le_sum
          (fun j hj => wordBound_jet_norm h (by have := mem_range.1 hj; omega))
        _ = _ := by norm_num [sum_range_succ]; ring) smoothEmbeddingConstant_nonneg).trans_eq (by ring)

theorem norm_coordinate_le i : ‖(EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  change ‖x i‖ ≤ 1*‖x‖
  simpa [one_mul] using PiLp.norm_apply_le x i

theorem wordBound_coordinate {s} {M} {A : SmoothL2Field Space}
    (h : WordBound s M A) (i : Fin 3) :
    WordBound s M (mapField (EuclideanSpace.proj i) A) :=
  wordBound_map h _ (norm_coordinate_le i)

end EulerOrdinarySobolev
