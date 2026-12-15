module
public import Euler.GevreyEnergyLimit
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
public import Euler.EnergyWordCoordinates
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Monotonicity of the actual finite Gevrey metric energy in the external cutoff. -/

noncomputable section

namespace EulerGevreyEnergyCutoff

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGevreyMetricComparison
  EulerGevreyMetricEstimate EulerGevreyEnergyLimit EulerEnergyWordCoordinates
  EulerWeightedCylinderEnergy EulerFiniteMetricEnergy EulerPacketWeights EulerBaseWordMetric

/-- The literal inclusion of external words into a larger cutoff. -/
def externalWordInclusion {N M : ℕ} (hNM : N ≤ M) (I : ExternalWord N) : ExternalWord M :=
  ⟨Fin.castLE (Nat.succ_le_succ hNM) I.1,I.2⟩

/-- Increasing the cutoff does not identify distinct derivative words. -/
theorem externalWordInclusion_injective {N M : ℕ} (hNM : N ≤ M) :
    Function.Injective (externalWordInclusion hNM) := by
  intro I J h
  obtain ⟨i,w⟩ := I
  obtain ⟨j,v⟩ := J
  have h1 := congrArg Sigma.fst h
  have hij : i=j := Fin.castLE_injective (Nat.succ_le_succ hNM) h1
  subst j
  have hw : w=v := by
    have hh := (Sigma.mk.inj h).2
    exact eq_of_heq hh
  subst v
  rfl

variable (period : ℝ) [Fact (0 < period)]

/-- The retained energy coordinates are identical in a larger cutoff. -/
theorem energyValues_inclusion {s N M q : ℕ} (hNM : N ≤ M) (hM : M+q ≤ s)
    (u : SobolevSpace period s) (I : ExternalWord N) :
    energyValues period q M hM u (externalWordInclusion hNM I) =
      energyValues period q N (by omega) u I := by
  funext a
  rw [energyValues_eq_word,energyValues_eq_word]
  rfl

/-- The literal finite Gevrey metric energy increases with its external derivative cutoff. -/
theorem energyNorm_cutoff_mono {s N M : ℕ} (hNM : N ≤ M) (hM : M+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    energyNorm period N (by omega) ρ K u ≤ energyNorm period M hM ρ K u := by
  unfold energyNorm weightedMetricSum
  apply Finset.sum_le_sum_of_injOn (externalWordInclusion hNM)
    (externalWordInclusion_injective hNM).injOn (Finset.subset_univ _)
  · intro I _
    rw [energyValues_inclusion]
    exact le_refl _
  · intro I _ _
    exact mul_nonneg (weight_pos hρ I.1.val).le (Real.sqrt_nonneg _)

end EulerGevreyEnergyCutoff
