module

public import Euler.ParameterSobolevLinear
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Euler.OperatorGevreyCalculus

@[expose] public section

/-!
# Multiplication preserves the radius of genuine fixed-Sobolev word blocks

Only coefficient blocks are compared with the coefficient radius. The input
field's ordered word sum passes directly through the Leibniz estimate.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem block_clm_apply_gevrey (directions : ι → P) q
    (A : P → E →L[ℝ] F) f
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
    Rc R C D (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ n x, coefficientBlock directions q A n x ≤ C*majorant Rc 0 n)
    d (hfield : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    n x :
    block directions q (fun y => A y (f y)) n x ≤ (3*C*D)*majorant R d n := by
  exact (block_clm_apply_le directions q A f hA hf n x).trans
    ((le_abs_self _).trans (by simpa [Nat.zero_add, EulerJetProductBounds.leibnizConvolution] using (sequence_product_majorant R C D (hRc.trans hRcR : 0 ≤ R) hC hD 0 d
        (coefficientBlock directions q A · x)
        (block directions q f · x) (fun k ↦ show |coefficientBlock directions q A k x| ≤ C*majorant R 0 k by
            rw [abs_of_nonneg (coefficientBlock_nonneg directions q A k x)]
            exact (hcoeff k x).trans (mul_le_mul_of_nonneg_left
              (majorant_radius_mono Rc R hRc hRcR 0 k) hC)) (fun k ↦ show |block directions q f k x| ≤ D*majorant R d k by
            rw [abs_of_nonneg (block_nonneg directions q f k x)]
            exact hfield k x) n)))

theorem block_add_gevrey (directions : ι → P) q
    (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    R C D d
    (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n)
    (hc : ∀ n x, block directions q g n x ≤ D*majorant R d n)
    n x :
    block directions q (f+g) n x ≤ (C+D)*majorant R d n := by grind [add_mul, block_add_le, add_le_add]

end EulerParameterWordGevrey
