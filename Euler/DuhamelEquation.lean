module

public import Euler.DuhamelDifferentiation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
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

/-! The actual heat Duhamel integral satisfies the inhomogeneous equation in L². -/

noncomputable section

namespace EulerDuhamelDifferentiation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The source tail has its genuine L² derivative by the fundamental theorem of calculus. -/
theorem source_tail_value_hasDerivAt {q} T hT
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) t :
    HasDerivAt (fun r => value period (∫ s in r..T, extendPath T hT f s))
      (-value period (extendPath T hT f t)) t := by
  rw [(show (fun r => value period (∫ s in r..T, extendPath T hT f s)) =
      fun r => -(∫ s in T..r, value period (extendPath T hT f s)) by
      funext r
      change (valueOperator period q) (∫ s in r..T, extendPath T hT f s) = _
      rw [← (valueOperator period q).intervalIntegral_comp_comm ((extendPath_continuous T hT f).intervalIntegrable r T),
        intervalIntegral.integral_symm]
      rfl)]
  apply ((((valueOperator period q).continuous.comp (extendPath_continuous T hT f)).integral_hasStrictDerivAt T t).hasDerivAt.fun_neg)

/-- The genuine free heat plus Duhamel candidate satisfies the actual inhomogeneous L² PDE. -/
theorem inhomogeneous_heat_value_hasDerivAt {q} hq ν (hν : 0 < ν)
    T hT f
    u₀ t (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (heatFlow period q ν r u₀ + duhamel period ν T hT f r))
      (ν • laplacianEvaluation period q hq (heatFlow period q ν t u₀ + duhamel period ν T hT f t) +
        value period (extendPath T hT f t)) t := by
  change HasDerivAt (fun r => value period (heatFlow period q ν r u₀) + value period (duhamel period ν T hT f r)) _ t
  simpa [map_add, smul_add, add_assoc] using ((heatFlow_value_hasDerivAt period hq ν hν u₀ t ht.1).fun_add ((fun {q : ℕ} hq ν (hν : 0 < ν)
      T hT f
      t (ht : t ∈ Ioo 0 T) ↦ show HasDerivAt (fun r => value period (duhamel period ν T hT f r))
        (ν • laplacianEvaluation period q hq (duhamel period ν T hT f t) +
          value period (extendPath T hT f t)) t by
      have hA := fullDuhamel_value_hasDerivAt period hq ν hν T hT f t
      rw [(fun {q : ℕ} hq (ν T : ℝ) hT
          f t (ht : t ∈ Icc 0 T) ↦ show (∫ s in Ioc 0 T, derivativeIntegrand period hq ν T hT f t s) =
            ν • laplacianEvaluation period q hq (duhamel period ν T hT f t) by
          simp only [← intervalIntegral.integral_of_le hT]
          change (∫ s in (0 : ℝ)..T, (Iic t).indicator
            (fun s => ν • laplacianEvaluation period q hq (heatFlow period q ν (t - s) (extendPath T hT f s))) s) = _
          calc
            _ = ∫ s in (0 : ℝ)..t, ν • laplacianEvaluation period q hq
                (heatFlow period q ν (t - s) (extendPath T hT f s)) :=
              intervalIntegral.integral_indicator ht
            _ = _ := (ν • laplacianEvaluation period q hq).intervalIntegral_comp_comm
              ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 t)) hq ν T hT f t ⟨ht.1.le, ht.2.le⟩] at hA
      have hd := hA.fun_sub (source_tail_value_hasDerivAt period T hT f t)
      simp [sub_neg_eq_add] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [(fun {q : ℕ} ν (hν : 0 < ν) T hT
          (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) t (ht : t ∈ Icc 0 T) ↦ show duhamel period ν T hT f t = fullDuhamel period ν T hT f t - ∫ s in t..T, extendPath T hT f s by
          have hc := shiftedHeat_continuous period ν T hT f t
          have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t T)
          rw [(show (∫ s in t..T, heatFlow period q ν (t - s) (extendPath T hT f s)) =
              ∫ s in t..T, extendPath T hT f s by
              apply intervalIntegral.integral_congr_ae
              filter_upwards [] with s hs
              rw [uIoc_of_le ht.2] at hs
              exact heatFlow_nonpositive period ν hν (t - s) (sub_nonpos.2 hs.1.le) _)] at h
          apply eq_sub_iff_add_eq.2 h) ν hν T hT f r ⟨hr.1.le, hr.2.le⟩]
      rfl) hq ν hν T hT f t ht))

end EulerDuhamelDifferentiation
