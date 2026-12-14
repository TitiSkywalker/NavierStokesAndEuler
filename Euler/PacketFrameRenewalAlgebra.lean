module
public import Euler.PacketScaledVelocityAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Mathlib.LinearAlgebra.CrossProduct
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Exact scaled cross and pressure algebra used by physical frame renewal. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerPacketRay EulerPacketFrameStability

theorem velocityNumerator_homogeneous (A : Fin 3 → Fin 3 → ℝ)
    (P Q N U V W : ℝ) (hV : V ≠ 0) :
    velocityNumerator A P Q N U V W =
      V*velocityNumerator A P Q N (U/V) 1 (W/V) := by
  unfold velocityNumerator
  field_simp

theorem scaling_cross_flux {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (hV : V 1 ≠ 0) :
    (∑ i : Fin 3,
      (_root_.crossProduct (fun j => s₀*rayScale ε j*R j) (fun j => velocityScale ε j*V j)) i *
        (∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction (scaledVelocityEntry a ε M) 0 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 1 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 2 (V 0/V 1) (V 2/V 1)) := by
  norm_num [Fin.sum_univ_three, _root_.cross_apply, velocityScale, rayScale,
    scaledVelocityEntry, frameCrossNumerator, rowAction, Fin.ext_iff,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

end EulerPacketMovingFrame
