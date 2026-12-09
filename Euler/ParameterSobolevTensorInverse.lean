module

public import Euler.ParameterSobolevCoefficient
public import Euler.ParameterSobolevGevrey
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# One-time coefficient absorption for a genuine fixed-Sobolev inverse

Only the given operator coefficients use tensor bounds. Forcing and solved
fields retain their literal fixed-base ordered-word blocks at the same radius.
-/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey
open scoped ContDiff

/-- For fixed q this is an explicit polynomial in the original inverse,
coefficient, and forcing constants. It has no grade dependence. -/
def inverseBlockCost (ι : Type*) [Fintype ι] (q : ℕ) (I Rc C D : ℝ) : ℝ :=
  1+sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*
    (sobolevCoefficientAmplitude ι q Rc C+D)

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The source radius is chosen once from coefficient data; each inverse
application increases the grade by one without changing that radius. -/
theorem inverse_block_gevrey_of_tensor (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) q
    (A : P → E →L[ℝ] E) u f
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    I Rc C D R (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinv : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant Rc 0 n)
    (hR : 2*inverseBlockCost ι q I Rc C D*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    d (hforce : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    n x : block directions q u n x ≤ majorant R (d+1) n := by
  have hB : 0 ≤ sobolevCoefficientAmplitude ι q Rc C :=
    sobolevCoefficientAmplitude_nonneg q Rc C hRc hC
  have hE := sobolevInverseCost_nonneg I _ ((norm_nonneg (inverse x)).trans (hinv x) : 0 ≤ I) hB q
  apply block_inverse_gevrey directions q A u f hA hu hf heq inverse hleft
    I (sobolevCoefficientAmplitude ι q Rc C) (sobolevCoefficientAmplitude ι q Rc C) D
    (inverseBlockCost ι q I Rc C D) (sobolevCoefficientRadius ι Rc) R
    hB hD (show 1 ≤ inverseBlockCost ι q I Rc C D by
        unfold inverseBlockCost
        linarith [mul_nonneg hE (add_nonneg hB hD)]) (show sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*
      sobolevCoefficientAmplitude ι q Rc C ≤ inverseBlockCost ι q I Rc C D by
        unfold inverseBlockCost
        nlinarith only [hd, hRc, hC, hD, hinv, hcoeff, hR, hforce, hB, hE]) (show sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*D ≤
      inverseBlockCost ι q I Rc C D by
        unfold inverseBlockCost
        nlinarith) (sobolevCoefficientRadius_nonneg Rc hRc) hR hinv
    (baseSize_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff) _ d hforce n x
  intro j y
  simpa [majorant, Nat.add_zero] using
    coefficientBlock_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff (j+1) y

end EulerParameterWordGevrey
