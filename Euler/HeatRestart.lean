module

public import Euler.MildWordEquation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact restart identities for the genuine cylinder heat and Bochner Duhamel integrals. -/

noncomputable section

namespace EulerHeatRestart

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerDuhamelDifferentiation EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Actual viscous heat obeys the semigroup law at nonnegative physical times. -/
theorem heatFlow_semigroup {q} ν (hν : 0 ≤ ν) s t (hs : 0 ≤ s) (ht : 0 ≤ t)
    u :
    heatFlow period q ν s (heatFlow period q ν t u) = heatFlow period q ν (s+t) u := by
  unfold heatFlow
  simp only [heatOperator_semigroup]
  apply congrArg (fun v => heatOperator period q v u)
  rw [mul_add, Real.toNNReal_add (by positivity : 0 ≤ 2*ν*s) (by positivity : 0 ≤ 2*ν*t)]

/-- The old-history and new-source identity written in elapsed time after the restart. -/
theorem duhamel_restart_shifted {q} ν (hν : 0 ≤ ν) T hT
    f a t (ha : 0 ≤ a) (ht : 0 ≤ t) :
    duhamel period ν T hT f (a+t) = heatFlow period q ν t (duhamel period ν T hT f a) +
      ∫ r in (0 : ℝ)..t, heatFlow period q ν (t-r) (extendPath T hT f (a+r)) := by
  have hh := (fun {q : ℕ} ν (hν : 0 ≤ ν) T hT
      f (a t : ℝ) (ha : 0 ≤ a) hat ↦ show duhamel period ν T hT f t = heatFlow period q ν (t-a) (duhamel period ν T hT f a) +
        ∫ s in a..t, heatFlow period q ν (t-s) (extendPath T hT f s) by
      rw [(fun {q : ℕ} ν (hν : 0 ≤ ν) T hT
          f (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) ↦ show heatFlow period q ν (t-a) (duhamel period ν T hT f a) =
            ∫ s in (0 : ℝ)..a, heatFlow period q ν (t-s) (extendPath T hT f s) by
          unfold duhamel
          rw [← (heatFlow period q ν (t-a)).intervalIntegral_comp_comm
            ((shiftedHeat_continuous period ν T hT f a).intervalIntegrable 0 a)]
          apply intervalIntegral.integral_congr_ae
          filter_upwards [] with s hs
          rw [uIoc_of_le ha] at hs
          simpa only [sub_add_sub_cancel] using (heatFlow_semigroup period ν hν (t-a) (a-s) (sub_nonneg.2 hat) (sub_nonneg.2 hs.2)
              (extendPath T hT f s))) ν hν T hT f a t ha hat]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable (μ := volume) 0 a)
        ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable (μ := volume) a t)).symm) ν hν T hT f a (a+t) ha (by linarith)
  rw [add_sub_cancel_left] at hh
  rw [hh]
  congr 1
  have hi := intervalIntegral.integral_comp_add_left
    (fun s => heatFlow period q ν (a+t-s) (extendPath T hT f s)) a (a := 0) (b := t)
  simp only [add_zero] at hi
  rw [(show (fun r => heatFlow period q ν (a+t-(a+r)) (extendPath T hT f (a+r))) =
      fun r => heatFlow period q ν (t-r) (extendPath T hT f (a+r)) by
      funext r
      congr 2
      ring)] at hi
  exact hi.symm

end EulerHeatRestart
