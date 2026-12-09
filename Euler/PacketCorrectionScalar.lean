module

import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Sets.VietorisTopology
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Real

@[expose] public section

/-! Explicit scalar choices for the actual drift-aware correction budget.
The error target is exp(-sqrt X), with X=k^ϑ in the source construction. -/

noncomputable section

namespace EulerPacketCorrectionScalar

open Set

def delta (X : ℝ) : ℝ := exp (-sqrt X)

def residual (k X : ℝ) : ℝ := 2*exp (-(7/10)*X*log k)

def initialRadius (R M Rc : ℝ) : ℝ := 1/(1+8*R+4*M*Rc+Rc)

theorem delta_pos X : 0 < delta X := exp_pos _

theorem delta_le_one X : delta X ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (sqrt_nonneg X))

/-- One polynomial inverse radius meets both packet-series and pressure-
inverse absorption requirements. -/
theorem initialRadius_bounds R M Rc (hR : 0 ≤ R) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) :
    0 < initialRadius R M Rc ∧ initialRadius R M Rc*(4*R) ≤ 1/2 ∧
      4*M*(initialRadius R M Rc*Rc) ≤ 1 ∧ initialRadius R M Rc*Rc ≤ 1 := by
  have hd : 0 < 1+8*R+4*M*Rc+Rc := by positivity
  have hmc : 0 ≤ M*Rc := mul_nonneg hM hRc
  unfold initialRadius
  refine ⟨one_div_pos.2 hd, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
    linarith
  · rw [show 4*M*(1/(1+8*R+4*M*Rc+Rc)*Rc) =
        (4*M*Rc)/(1+8*R+4*M*Rc+Rc) by ring, div_le_iff₀ hd]
    linarith
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
    linarith

/-- The actual residual envelope wins over the Gronwall factor with an
explicit linear bound on the source growth cost. -/
theorem residual_small C T k X (hX : 64 ≤ X) (hk : 1 ≤ log k)
    (hgrowth : 3*C*T ≤ X/4) :
    2*residual k X*exp (3*C*T) ≤ delta X/2 := by
  have hX0 : 0 ≤ X := by linarith
  have hh := exp_le_exp.2 (show log 8 + (-(7/10)*X*log k+3*C*T) ≤ -sqrt X by linarith only [hX0,((sqrt_le_left (by linarith)).2 (by nlinarith) : sqrt X ≤ X/8),((log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)).trans (by linarith) : log 8 ≤ X/8),(le_mul_of_one_le_right hX0 hk : X ≤ X*log k),hgrowth])
  rw [exp_add,exp_log (by norm_num : (0 : ℝ) < 8),exp_add] at hh
  unfold residual delta
  linarith only [hh]

/-- The two elementary frequency guards control the radius loss caused
by the actual O(1/k) drift and the chosen error target. -/
theorem radius_decay C T D ρ0 k X (hk : 0 < k)
    (hfrequency : 8*C*T*D ≤ ρ0*k)
    (herror : 8*C*T ≤ ρ0*exp (sqrt X)) :
    2*C*(D/k+delta X)*T ≤ ρ0/2 := by
  linarith only [(show 8*C*T*(D/k) ≤ ρ0 by
      calc
        _ = (8*C*T*D)/k := by ring
        _ ≤ ρ0 := (div_le_iff₀ hk).2 hfrequency),(show 8*C*T*delta X ≤ ρ0 by
      rw [delta,exp_neg,← div_eq_mul_inv]
      exact (div_le_iff₀ (exp_pos _)).2 herror)]

def radius (T C D ρ0 k X : ℝ) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => ρ0-2*C*(D/k+delta X)*t.val,
    continuous_const.sub (continuous_const.mul continuous_subtype_val)⟩

theorem radius_bounds T C D ρ0 k X (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 < k)
    (hdecay : 2*C*(D/k+delta X)*T ≤ ρ0/2) t :
    ρ0/2 ≤ radius T C D ρ0 k X t ∧ radius T C D ρ0 k X t ≤ ρ0 := by
  have hs : 0 ≤ 2*C*(D/k+delta X) := mul_nonneg (mul_nonneg (by norm_num) hC)
      (add_nonneg (div_nonneg hD hk.le) (delta_pos X).le)
  have hu := mul_nonneg hs t.property.1
  have hl := (mul_le_mul_of_nonneg_left t.property.2 hs).trans hdecay
  change ρ0/2 ≤ ρ0-2*C*(D/k+delta X)*t.val ∧ ρ0-2*C*(D/k+delta X)*t.val ≤ ρ0
  constructor <;> linarith

end EulerPacketCorrectionScalar
