module

public import Euler.ParameterSobolevOperations
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Scalar normalization preserves the external word radius and fixed Sobolev order. -/

noncomputable section

namespace EulerParameterWordGevrey

open EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

@[simp] theorem block_zero_function (directions : ι → P) q n x :
    block directions q (fun _ => (0 : E)) n x = 0 := le_antisymm (show block directions q (fun _ => (0 : E)) n x ≤ 0 by simpa [zero_smul, abs_zero, zero_mul] using (block_smul_le directions q (0 : ℝ) (fun _ => (0 : E)) contDiff_const n x)) (block_nonneg directions q _ n x)

/-- Normalize a positive scalar envelope without changing R, d, or q. -/
theorem block_normalize_bound (directions : ι → P) q
    (f : P → E) (hf : ContDiff ℝ ∞ f) A (hA : 0 < A)
    R C d n x
    (hb : block directions q f n x ≤ A*(C*majorant R d n)) :
    block directions q (A⁻¹ • f ·) n x ≤ C*majorant R d n := by
  have hs := block_smul_le directions q A⁻¹ f hf n x
  rw [abs_of_pos (inv_pos.2 hA)] at hs
  calc
    _ ≤ A⁻¹*(A*(C*majorant R d n)) :=
      hs.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hA.le))
    _ = C*majorant R d n := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- Restore the same scalar envelope after estimating a normalized actual solution. -/
theorem block_restore_bound (directions : ι → P) q
    (f g : P → E) (hf : ContDiff ℝ ∞ f) A (hA : 0 ≤ A)
    (he : ∀ y, g y = A • f y) R C d n x
    (hb : block directions q f n x ≤ C*majorant R d n) :
    block directions q g n x ≤ A*(C*majorant R d n) := by
  rw [(funext he : g = fun y => A • f y)]
  have hs := block_smul_le directions q A f hf n x
  rw [abs_of_nonneg hA] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hb hA)

/-- A vanishing zeroth external block forces the actual value to vanish. -/
theorem value_zero_of_block_zero_bound (directions : ι → P) q
    (f : P → E) x (h : block directions q f 0 x ≤ 0) : f x = 0 := by
  rw [block_zero] at h
  exact norm_eq_zero.1 (le_antisymm ((norm_le_baseSize directions q f x).trans h) (norm_nonneg _))

end EulerParameterWordGevrey
