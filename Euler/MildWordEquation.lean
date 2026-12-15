module
public import Euler.MildEquationBridge
public import Euler.VolterraFixedPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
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
import Euler.SobolevWordBlocks
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Every available finite derivative word of the actual viscous mild solution satisfies its differentiated L² equation. -/

noncomputable section

namespace EulerMildWordEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution EulerDuhamelDifferentiation
  EulerMildEquationBridge EulerSobolevWordBlocks
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Applying a bounded linear spatial map to an actual continuous Sobolev time path. -/
def mapPath {p q : ℕ} (T : ℝ) (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, SobolevSpace period p) :=
  ⟨fun t => A (u t), A.continuous.comp u.continuous⟩

/-- Every bounded heat-commuting spatial map commutes with the actual Duhamel integral. -/
theorem map_duhamel {p q : ℕ} (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    A (duhamel period ν T hT f t) = duhamel period ν T hT (mapPath period T A f) t := by
  unfold duhamel
  rw [← A.intervalIntegral_comp_comm ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  exact hA _ _

/-- The gained-kernel mild formula implies the ordinary Duhamel formula at the lower Sobolev order. -/
theorem viscous_mild_truncated_formula {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period q (u t) = heatFlow period q ν t.val (truncateOperator period q u₀) +
      duhamel period ν T hT (pathNonlinearity T F hF u) t.val := by
  let f := pathNonlinearity T F hF u
  have hc := truncate_heatConvolution period ν hν T hT f t
  rw [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t] at hc
  rw [hsol t, map_add, truncate_heatOperator]
  change heatFlow period q ν t.val (truncateOperator period q u₀) +
    truncateOperator period q (∫ r in (0 : ℝ)..t.val,
      heatKernel period q ν hν r (extendPath T hT f (t.val-r))) = _
  rw [hc]

/-- Any bounded heat-commuting derivative block of the constructed mild solution satisfies its actual L² evolution. -/
theorem viscous_mild_block_hasDerivAt {p q : ℕ} (hp : 2 ≤ p)
    (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (A (truncateOperator period q (extendPath T hT u r))))
      (ν • laplacianEvaluation period p hp (A (truncateOperator period q (u ⟨t, ht.1.le, ht.2.le⟩))) +
        value period (A (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩)))) t := by
  let f := pathNonlinearity T F hF u
  let v := mapPath period T (A.comp (truncateOperator period q)) u
  have hv : ∀ s : Icc (0 : ℝ) T, v s = heatFlow period p ν s.val (A (truncateOperator period q u₀)) +
      duhamel period ν T hT (mapPath period T A f) s.val := by
    intro s
    change A (truncateOperator period q (u s)) = _
    rw [viscous_mild_truncated_formula period ν hν T hT u₀ F hF u hsol s, map_add, map_duhamel period A hA]
    congr 1
    exact hA _ _
  exact ordinary_mild_hasDerivAt period hp ν hν T hT (A (truncateOperator period q u₀))
    (mapPath period T A f) v hv t ht

end EulerMildWordEquation
