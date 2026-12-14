module
public import Euler.PacketSourceFrequency
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual correction target absorbs every fixed power of the frequency. -/

noncomputable section

namespace EulerPacketSourceFrequency

open Real Filter EulerPacketCorrectionScalar
open scoped Topology

theorem sqrt_expansion_eq (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (expansion k) = k^(theta/2) := by
  rw [expansion, Real.sqrt_eq_rpow, ← Real.rpow_mul hk]
  congr 1
  ring

/-- The target from the actual scalar construction decays faster than
every fixed inverse power; no rate is assumed as a separate hypothesis. -/
theorem delta_mul_rpow_tendsto_zero (p : ℝ) :
    Tendsto (fun k : ℝ => k^p*delta (expansion k)) atTop (𝓝 0) := by
  have h := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (p/(theta/2)) 1 (by norm_num)).comp
      (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/2))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  dsimp [Function.comp_def, delta]
  rw [sqrt_expansion_eq k hk.le, ← Real.rpow_mul hk.le]
  have hp : theta/2*(p/(theta/2))=p := by field_simp [theta]
  rw [hp]
  simp

/-- Any fixed source multiplier is eventually smaller than an arbitrary
fixed inverse power of the frequency. -/
theorem correction_eventually_lt_inverse_power (C p : ℝ) :
    ∀ᶠ k : ℝ in atTop, C*delta (expansion k) < k^(-p) := by
  have h := (delta_mul_rpow_tendsto_zero p).const_mul C
  have hsmall : ∀ᶠ k : ℝ in atTop, C*(k^p*delta (expansion k)) < 1 :=
    h.eventually (Iio_mem_nhds (by simp : C*0 < (1 : ℝ)))
  filter_upwards [hsmall,eventually_gt_atTop (0 : ℝ)] with k he hk
  rw [Real.rpow_neg hk.le]
  rw [← one_div]
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hk p)).mpr
  simpa only [mul_assoc, mul_comm] using he

end EulerPacketSourceFrequency
