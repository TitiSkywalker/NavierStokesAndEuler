module
public import Euler.LpSmoothFieldJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Mathlib.Topology.Homotopy.Basic
public import Euler.LpSmoothFamilyJets
public import Euler.TimeLpBoundedMap
import Euler.TerminalTimePrimitive
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Actual spatial derivatives of the forcing supply the time-space translation hypotheses. -/

noncomputable section


namespace EulerMeanForcing

open MeasureTheory EulerSmoothLimit EulerLpTranslation EulerLpDerivative
  EulerTimeLp EulerTimeLpBoundedMap EulerLpSmoothFamily Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem orbitJet_memLp (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T)) (n : ℕ) (a : Space) :
    MemLp (fun t => iteratedFDeriv ℝ n (fun b : Space => translation b (A t).toLp) a)
      2 (timeMeasure T) := by
  have h := ((hA n).continuousLinearMap_comp (translation (V := Space [×n]→L[ℝ] V) a).toContinuousLinearMap).continuousLinearMap_comp
    (multilinearBundling (P := Space) (V := V) volume n)
  exact h.ae_eq (Eventually.of_forall (fun t => (A t).iteratedFDeriv_translation_eq n a |>.symm))

def forcingFamily (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T)) :
    SmoothFamily (timeMeasure T) Space (L2Space V) where
  field a t := translation a (A t).toLp
  smooth := Eventually.of_forall (fun t => (A t).translation_contDiff)
  jet n a := (orbitJet_memLp T A hA n a).toLp
    (fun t => iteratedFDeriv ℝ n (fun b : Space => translation b (A t).toLp) a)
  jet_ae n a := (orbitJet_memLp T A hA n a).coeFn_toLp
  bound n := (hA n).norm.toLp (fun t => ‖(A t).jetLp n‖)
  bounded n := by
    filter_upwards [(hA n).norm.coeFn_toLp] with t ht
    intro a
    rw [ht]
    exact (A t).norm_iteratedFDeriv_translation_le n a

theorem forcingFamily_value_eq (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t => (A t).toLp) (a : Space) :
    (forcingFamily T A hA).value a = timeLiftIsometry T (translation a) f := by
  apply Lp.ext
  filter_upwards [(forcingFamily T A hA).value_ae a,
    timeLift_ae T (translation a).toContinuousLinearMap f, hf] with t hv ht he
  change (forcingFamily T A hA).value a t = timeLift T (translation a).toContinuousLinearMap f t
  rw [hv, ht, he]
  rfl

/-- Smooth forcing slices with actual square-integrable spatial jets have a smooth Bochner translation orbit. -/
theorem forcing_translation_contDiff (T : ℝ) (A : ℝ → SmoothL2Field V)
    (hA : ∀ n, MemLp (fun t => (A t).jetLp n) 2 (timeMeasure T))
    (f : TimeLp T (L2Space V)) (hf : f =ᵐ[timeMeasure T] fun t => (A t).toLp) :
    ContDiff ℝ ∞ (fun a : Space => timeLiftIsometry T (translation a) f) := by
  have he : (fun a : Space => timeLiftIsometry T (translation a) f) = (forcingFamily T A hA).value :=
    funext (fun a => (forcingFamily_value_eq T A hA f hf a).symm)
  rw [he]
  exact (forcingFamily T A hA).contDiff_value

end EulerMeanForcing
