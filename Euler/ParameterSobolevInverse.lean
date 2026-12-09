module

public import Euler.ParameterSobolevBlocks
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# The actual inverse estimate at a fixed Sobolev order

Differentiate the genuine equation once at each of finitely many base
indices. The resulting constant is a fixed polynomial recursion in the
ordinary inverse norm and the finite coefficient-jet bound. It does not
depend on any external derivative order or factorial shift.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

/-- A fixed finite recursion of polynomial base-order inverse constants. -/
def sobolevInverseCost (I B : ℝ) : ℕ → ℝ
  | 0 => I
  | q+1 => I+sobolevInverseCost I B q+(2 : ℝ)^q*B*(sobolevInverseCost I B q)^2

theorem sobolevInverseCost_nonneg I B (hI : 0 ≤ I) (hB : 0 ≤ B) q :
    0 ≤ sobolevInverseCost I B q := by
  induction q with
  | zero => exact hI
  | succ q ih => simp [sobolevInverseCost]; positivity

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Fixed-order Sobolev boundedness of an actual inverse equation.
Every derivative is an ordinary derivative of the original smooth functions. -/
theorem baseSize_inverse_bound (directions : ι → P)
    (A : P → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A) x
    (inverse : E →L[ℝ] E) (hleft : ∀ v, inverse (A x v) = v)
    I B (hinv : ‖inverse‖ ≤ I) :
    ∀ (q : ℕ) (u f : P → E), ContDiff ℝ ∞ u → ContDiff ℝ ∞ f →
      (∀ y, A y (u y) = f y) → baseSize directions q A x ≤ B →
      baseSize directions q u x ≤ sobolevInverseCost I B q*baseSize directions q f x := by
  have hI : 0 ≤ I := (norm_nonneg inverse).trans hinv
  intro q
  induction q with
  | zero =>
    intro u f _ _ heq _
    rw [baseSize_zero, baseSize_zero, sobolevInverseCost]
    rw [(show u x = inverse (f x) by rw [← heq x, hleft])]
    exact (inverse.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  | succ q ih =>
    intro u f hu hf heq hAb
    have hB : 0 ≤ B := (baseSize_nonneg directions (q+1) A x).trans hAb
    let C := sobolevInverseCost I B q
    let N := baseSize directions (q+1) f x
    have hC : 0 ≤ C := sobolevInverseCost_nonneg I B hI hB q
    have hN : 0 ≤ N := baseSize_nonneg directions (q+1) f x
    have hD : baseSize directions q A x ≤ B :=
      (baseSize_mono directions A x (Nat.le_succ q)).trans hAb
    have huq : baseSize directions q u x ≤ C*N :=
      (ih u f hu hf heq hD).trans
        (mul_le_mul_of_nonneg_left (baseSize_mono directions f x (Nat.le_succ q)) hC)
    have hdf : (∑ i, baseSize directions q (directional directions f i) x) ≤ N := by grind [baseSize_succ, norm_nonneg]
    have hdA : (∑ i, baseSize directions q (directional directions A i) x) ≤ B := by grind [baseSize_succ, norm_nonneg]
    rw [baseSize_succ directions q u hu x]
    calc
      _ ≤ I*N+C*(N+(2 : ℝ)^q*B*(C*N)) := add_le_add (show ‖u x‖ ≤ I*N by
          rw [(show u x = inverse (f x) by rw [← heq x, hleft])]
          exact (inverse.le_opNorm (f x)).trans
            (mul_le_mul hinv (norm_le_baseSize directions (q+1) f x) (norm_nonneg _) hI)) (show (∑ i, baseSize directions q (directional directions u i) x) ≤
        C*(N+(2 : ℝ)^q*B*(C*N)) by
                calc
                  _ ≤ ∑ i, C*(baseSize directions q (directional directions f i) x+
                      (2 : ℝ)^q*baseSize directions q (directional directions A i) x*baseSize directions q u x) :=
                    sum_le_sum (fun i _ => (fun i ↦ show baseSize directions q (directional directions u i) x ≤
                  C*(baseSize directions q (directional directions f i) x+
                    (2 : ℝ)^q*baseSize directions q (directional directions A i) x*baseSize directions q u x) by
                        let fᵢ := directional directions f i-fun y => directional directions A i y (u y)
                        apply (ih (directional directions u i) fᵢ (directional_contDiff directions u hu i) ((directional_contDiff directions f hf i).sub
                            ((directional_contDiff directions A hA i).clm_apply hu) : ContDiff ℝ ∞ fᵢ) (fun y ↦ show A y (directional directions u i y) = fᵢ y by
                            change A y (directional directions u i y) =
                              directional directions f i y-directional directions A i y (u y)
                            apply eq_sub_iff_add_eq.2
                            exact (congrFun (directional_bilinear directions
                                ((apply ℝ E).flip) A u hA hu i) y).symm.trans (congrArg (fun g => directional directions g i y) (funext heq))) hD).trans
                        apply mul_le_mul_of_nonneg_left _ hC
                        exact (baseSize_sub_le directions q (directional directions f i)
                          (fun y => directional directions A i y (u y)) (directional_contDiff directions f hf i)
                          ((directional_contDiff directions A hA i).clm_apply hu) x).trans
                          (add_le_add le_rfl (baseSize_clm_apply_le directions q (directional directions A i) u
                            (directional_contDiff directions A hA i) hu x))) i)
                  _ = C*((∑ i, baseSize directions q (directional directions f i) x)+
                      (2 : ℝ)^q*(∑ i, baseSize directions q (directional directions A i) x)*baseSize directions q u x) := by
                    simp [← mul_sum, sum_add_distrib, ← sum_mul]
                  _ ≤ C*(N+(2 : ℝ)^q*B*(C*N)) := by
                    gcongr
                    exact baseSize_nonneg directions q u x)
      _ = sobolevInverseCost I B (q+1)*baseSize directions (q+1) f x := by
        simp [sobolevInverseCost, C]
        ring

end EulerParameterWordGevrey
