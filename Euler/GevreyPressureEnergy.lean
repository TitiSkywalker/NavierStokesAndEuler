module
public import Euler.GevreyPressureShifted
import Euler.GevreyPressureTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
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
import Euler.GevreyLowNorms
public import Euler.BasePressureCommutator
import Euler.PressureCommutatorWeights
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The actual pressure commutators occurring in the Gevrey energy estimate. -/

noncomputable section

namespace EulerGevreyPressureEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBasePressureCommutator EulerGevreyPressureTransport EulerH6Nonlinear
  EulerSobolevTransportCommutator EulerSobolevCoefficientPressure EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

/-- The actual weighted H⁶ external pressure commutator norm. -/
def externalPressureNorm {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), weight ρ n * commutatorBlock K (toJet period p) 6 n

/-- The actual weighted L² base pressure commutator norm. -/
def basePressureNorm {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n : Fin (N+1), weight ρ n.val * basePressureBlock period K (toJet period p) n.val (by have := n.isLt; omega)

/-- Ordinary coefficient-product control for the actual external pressure commutator. -/
theorem externalPressureNorm_unshifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    externalPressureNorm period K N ρ p ≤ weightedCoefficient period K 6 N ρ * weightedNorm period 6 N ρ p := by
  have hpoint (n : ℕ) (hn : n ≤ N) : commutatorBlock K (toJet period p) 6 n ≤
      leibnizConvolution (coefficientBlock period K 6) (blockNorm period (toJet period p) 6) n := by
    apply (commutatorBlock_bound K (toJet period p) (by omega : n+6 ≤ s)).trans
    exact sub_le_self _ (mul_nonneg (coefficientBlock_nonneg K) (blockNorm_nonneg _))
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n (by have := Finset.mem_range.mp hn; omega)) (weight_pos hρ n).le)
  exact h.trans (EulerWeightedConvolution.unshifted_product_sum ρ hρ N _ _
    (fun _ => coefficientBlock_nonneg K) (fun _ => blockNorm_nonneg _))

/-- External pressure commutators use only shifted pressure orders strictly below the chosen cutoff. -/
theorem externalPressureNorm_shifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : (N+1)+6 ≤ s) (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ*Rc ≤ 1/2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N+1 → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (p : SobolevSpace period s) :
    externalPressureNorm period K (N+1) ρ p ≤ 2*Rc*shiftedPressureNorm period N ρ p :=
  commutatorBlock_weighted_shifted period K (toJet period p) (N+1) hN ρ Rc hρ hRc hsmall hcoeff

/-- Actual base pressure commutators are controlled by the unshifted one-order-lower pressure norm. -/
theorem basePressureNorm_lower {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    basePressureNorm period K N hN ρ p ≤ 448*baseCoefficientSum period K*weightedNorm period 5 N ρ p :=
  basePressure_weighted_bound period K (toJet period p) N hN ρ hρ

/-- The same actual base commutators can be controlled by an available H⁶ pressure bound. -/
theorem basePressureNorm_unshifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    basePressureNorm period K N hN ρ p ≤ 448*baseCoefficientSum period K*weightedNorm period 6 N ρ p :=
  (basePressureNorm_lower period K N hN ρ hρ p).trans (mul_le_mul_of_nonneg_left
    (weightedNorm_mono period (by norm_num : 5 ≤ 6) N ρ hρ p)
    (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K)))

end EulerGevreyPressureEnergy
