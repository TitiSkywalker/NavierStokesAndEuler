module
public import Euler.LpDerivativeMap
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime.Timestamp
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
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
public import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The L² derivative-field construction is a contraction between the actual Banach spaces. -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

def bundlingLinear : Lp (P →L[ℝ] V) 2 μ →ₗ[ℝ] (P →L[ℝ] Lp V 2 μ) where
  toFun := derivativeMap μ
  map_add' D E := by
    apply ContinuousLinearMap.ext
    intro a
    exact ((ContinuousLinearMap.apply ℝ V a).compLpL 2 μ).map_add D E
  map_smul' c D := by
    apply ContinuousLinearMap.ext
    intro a
    exact ((ContinuousLinearMap.apply ℝ V a).compLpL 2 μ).map_smul c D

def derivativeBundling : Lp (P →L[ℝ] V) 2 μ →L[ℝ] (P →L[ℝ] Lp V 2 μ) where
  toLinearMap := bundlingLinear μ
  cont := AddMonoidHomClass.continuous_of_bound (bundlingLinear (P := P) (V := V) μ) 1
    (fun D => by
      change ‖derivativeMap μ D‖ ≤ 1 * ‖D‖
      simpa only [one_mul] using derivativeMap_norm_le μ D)

@[simp] theorem derivativeBundling_apply (D : Lp (P →L[ℝ] V) 2 μ) :
    derivativeBundling μ D = derivativeMap μ D := rfl

theorem derivativeBundling_norm_le_one : ‖derivativeBundling (P := P) (V := V) μ‖ ≤ 1 :=
  (derivativeBundling (P := P) (V := V) μ).opNorm_le_bound zero_le_one (fun D => by
    change ‖derivativeMap μ D‖ ≤ 1 * ‖D‖
    simpa only [one_mul] using derivativeMap_norm_le μ D)

end EulerLpDerivative
