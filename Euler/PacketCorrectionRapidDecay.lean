module

public import Euler.PacketSourceFrequency
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! The actual correction target absorbs every fixed power of the frequency. -/

noncomputable section

namespace EulerPacketSourceFrequency

open Real Filter EulerPacketCorrectionScalar
open scoped Topology

/-- Any fixed source multiplier is eventually smaller than an arbitrary
fixed inverse power of the frequency. -/
theorem correction_eventually_lt_inverse_power (C p : ℝ) :
    ∀ᶠ k in atTop, C*delta (expansion k) < k^(-p) := by
  filter_upwards [((((show Tendsto (fun k => k^p*delta (expansion k)) atTop (𝓝 0) by
      apply ((_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
          (p/(theta/2)) 1 (by norm_num)).comp
            (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/2))).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      dsimp [Function.comp_def, delta]
      rw [(fun k hk ↦ show sqrt (expansion k) = k^(theta/2) by
          rw [expansion, sqrt_eq_rpow, ← rpow_mul hk]
          congr 1
          ring) k hk.le, ← rpow_mul hk.le]
      rw [(show theta/2*(p/(theta/2))=p by field_simp [theta])]
      simp)).const_mul C).eventually (Iio_mem_nhds (by simp : C*0 < (1 : ℝ))) : ∀ᶠ k in atTop, C*(k^p*delta (expansion k)) < 1),eventually_gt_atTop (0 : ℝ)] with k he hk
  rw [rpow_neg hk.le, ← one_div]
  apply (lt_div_iff₀ (rpow_pos_of_pos hk p)).2
  simpa [mul_assoc, mul_comm] using he

end EulerPacketSourceFrequency
