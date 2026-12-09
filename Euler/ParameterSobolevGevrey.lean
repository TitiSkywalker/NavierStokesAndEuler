module

public import Euler.ParameterWordInverse
public import Euler.ParameterSobolevCommutator
public import Euler.ParameterSobolevInverse
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# A single-radius inverse estimate in genuine fixed Sobolev blocks

The fixed Sobolev inverse bound is applied to each actual external word.
Its commutator contains only positive external coefficient derivatives.
Consequently the original factorial radius is preserved at every grade.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset EulerJetProductBounds EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Genuine fixed-Sobolev external-word recurrence with the computed base inverse constant. -/
theorem block_inverse_recurrence (directions : ι → P) q
    (A : P → E →L[ℝ] E) u f
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y) x
    (inverse : E →L[ℝ] E) (hleft : ∀ v, inverse (A x v) = v)
    I B (hinv : ‖inverse‖ ≤ I) (hbase : baseSize directions q A x ≤ B)
    n :
    block directions q u n x ≤ sobolevInverseCost I B q*
      (block directions q f n x+∑ j ∈ range n,
        (n.choose (j+1) : ℝ)*coefficientBlock directions q A (j+1) x*
          block directions q u (n-(j+1)) x) := by
  simpa [commutatorConvolution_eq_sum] using (((show block directions q u n x ≤ sobolevInverseCost I B q*
      (block directions q f n x+commutatorBlock directions q A u n x) by
         calc
           _ ≤ ∑ w, sobolevInverseCost I B q*
               (baseSize directions q (wordDerivative directions f w) x+
                 baseSize directions q (wordCommutator directions A u w) x) :=
             sum_le_sum (fun w _ => (fun w ↦ show baseSize directions q (wordDerivative directions u w) x ≤
             sobolevInverseCost I B q*(baseSize directions q (wordDerivative directions f w) x+
               baseSize directions q (wordCommutator directions A u w) x) by
                 let g := wordDerivative directions f w-wordCommutator directions A u w
                 exact (baseSize_inverse_bound directions A hA x inverse hleft I B hinv q
                   (wordDerivative directions u w) g (wordDerivative_contDiff directions u hu w) ((wordDerivative_contDiff directions f hf w).sub
                       (wordCommutator_contDiff directions A u hA hu w) : ContDiff ℝ ∞ g) (fun y ↦ show A y (wordDerivative directions u w y) = g y by
                       change A y (wordDerivative directions u w y) = wordDerivative directions f w y-
                         (wordDerivative directions (fun z => A z (u z)) w y-A y (wordDerivative directions u w y))
                       rw [(funext heq : (fun y => A y (u y)) = f)]
                       abel) hbase).trans
                   (mul_le_mul_of_nonneg_left (baseSize_sub_le directions q _ _
                     (wordDerivative_contDiff directions f hf w) (wordCommutator_contDiff directions A u hA hu w) x) (sobolevInverseCost_nonneg I B ((norm_nonneg inverse).trans hinv : 0 ≤ I) ((baseSize_nonneg directions q A x).trans hbase : 0 ≤ B) q : 0 ≤ sobolevInverseCost I B q))) w)
           _ = _ := by rw [← mul_sum, sum_add_distrib]; rfl)).trans
       (mul_le_mul_of_nonneg_left (add_le_add le_rfl (commutatorBlock_bound directions q A u hA hu n x))
         (sobolevInverseCost_nonneg I B ((norm_nonneg inverse).trans hinv : 0 ≤ I) ((baseSize_nonneg directions q A x).trans hbase : 0 ≤ B) q)))

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- One factorial shift in fixed Hq, using the identical input and output
radius and constants independent of the input shift and external order. -/
theorem block_inverse_gevrey (directions : ι → P) q
    (A : P → E →L[ℝ] E) u f
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    I B C D M Rc R (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hM : 1 ≤ M) (hMC : sobolevInverseCost I B q*C ≤ M)
    (hMD : sobolevInverseCost I B q*D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R)
    (hinv : ∀ x, ‖inverse x‖ ≤ I) (hbase : ∀ x, baseSize directions q A x ≤ B)
    (hcoeff : ∀ j x, coefficientBlock directions q A (j+1) x ≤ C*(Rc^(j+1)*((j+1).factorial : ℝ)^2))
    d (hforce : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    n x : block directions q u n x ≤ majorant R (d+1) n := by
  apply triangular_inverse_majorant M Rc R hM hRc hR d
    (majorant R d ·) (block directions q u · x) (fun _ => le_rfl) _ n
  intro k
  let S : ℝ := ∑ j ∈ range k, (k.choose (j+1) : ℝ)*Rc^(j+1)*
    ((j+1).factorial : ℝ)^2*block directions q u (k-(j+1)) x
  have hb : block directions q u k x ≤ sobolevInverseCost I B q*(D*majorant R d k+C*S) :=
    (block_inverse_recurrence directions q A u f hA hu hf heq x
        (inverse x) (hleft x) I B (hinv x) (hbase x) k).trans (mul_le_mul_of_nonneg_left (add_le_add (hforce k x) (show (∑ j ∈ range k, (k.choose (j+1) : ℝ)*coefficientBlock directions q A (j+1) x*
      block directions q u (k-(j+1)) x) ≤ C*S by
        dsimp [S]
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        convert (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hcoeff j x) (Nat.cast_nonneg (k.choose (j+1))))
            (block_nonneg directions q u (k-(j+1)) x)) using 1
        ring)) (sobolevInverseCost_nonneg I B ((norm_nonneg (inverse x)).trans (hinv x) : 0 ≤ I) ((baseSize_nonneg directions q A x).trans (hbase x) : 0 ≤ B) q))
  have h₁ := mul_le_mul_of_nonneg_right hMC (sum_nonneg (fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hRc _)) (sq_nonneg _))
      (block_nonneg directions q u _ x)) : 0 ≤ S)
  have h₂ := mul_le_mul_of_nonneg_right hMD (majorant_nonneg R (show 0 ≤ R by nlinarith) d k)
  change block directions q u k x ≤ M*(majorant R d k+S)
  linarith

end EulerParameterWordGevrey
