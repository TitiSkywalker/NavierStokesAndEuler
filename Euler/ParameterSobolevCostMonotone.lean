module

public import Euler.ParameterSobolevTensorInverse
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Monotonicity of the explicit finite-order inverse polynomials. These
lemmas replace actual operator constants by source-scale upper bounds. -/

noncomputable section

namespace EulerParameterWordGevrey

theorem sobolevInverseCost_mono {I J B C}
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hIJ : I ≤ J) (hBC : B ≤ C) q :
    sobolevInverseCost I B q ≤ sobolevInverseCost J C q := by
  induction q with
  | zero => exact hIJ
  | succ q ih =>
    have hq := sobolevInverseCost_nonneg I B hI hB q
    have hC := hB.trans hBC
    simp [sobolevInverseCost]
    gcongr

theorem sobolevCoefficientAmplitude_mono {ι} [Fintype ι]
    q {R C D} (hR : 0 ≤ R) (hCD : C ≤ D) :
    sobolevCoefficientAmplitude ι q R C ≤ sobolevCoefficientAmplitude ι q R D := by
  unfold sobolevCoefficientAmplitude
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD (by positivity))
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg (sobolevCoefficientRadius_nonneg (ι := ι) R hR) k) (sq_nonneg _))

theorem inverseBlockCost_mono {ι} [Fintype ι]
    q {I J R C C' D D'}
    (hI : 0 ≤ I) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hIJ : I ≤ J) (hCC : C ≤ C') (hDD : D ≤ D') :
    inverseBlockCost ι q I R C D ≤ inverseBlockCost ι q J R C' D' := by
  have hB := sobolevCoefficientAmplitude_nonneg (ι := ι) q R C hR hC
  have hBC := sobolevCoefficientAmplitude_mono (ι := ι) q hR hCC
  exact add_le_add le_rfl (mul_le_mul (sobolevInverseCost_mono hI hB hIJ hBC q) (add_le_add hBC hDD) (add_nonneg hB hD) (sobolevInverseCost_nonneg J (sobolevCoefficientAmplitude ι q R C')
      (hI.trans hIJ) (hB.trans hBC) q))

end EulerParameterWordGevrey
