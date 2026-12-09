module

public import Euler.VolterraConvolution
public import Euler.SobolevHeatGenerator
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
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ParametricIntegral
open Filter

@[expose] public section

/-! Differentiation of the actual heat Duhamel integral in L² from finite Sobolev forcing. -/

noncomputable section

namespace EulerDuhamelDifferentiation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The chosen real-time extension is exactly the identity at nonpositive times. -/
theorem heatFlow_nonpositive {q} ν (hν : 0 < ν) t (ht : t ≤ 0)
    u : heatFlow period q ν t u = u := by
  rw [heatFlow, Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), heatOperator_zero]

/-- The full fixed-interval heat integrand is continuous, with the source path extended by clamping. -/
theorem shiftedHeat_continuous {q} ν T hT
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) t :
    Continuous (fun s => heatFlow period q ν (t - s) (extendPath T hT f s)) := by
  have hp : Continuous (fun s => (t - s, extendPath T hT f s)) :=
    (continuous_const.sub continuous_id).prodMk (extendPath_continuous T hT f)
  exact Continuous.comp
    (g := fun p => heatFlow period q ν p.1 p.2)
    (f := fun s => (t - s, extendPath T hT f s)) ((fun ν ↦ show Continuous (fun p : ℝ × SobolevSpace period q => heatFlow period q ν p.1 p.2) by
        have hp : Continuous (fun p : ℝ × SobolevSpace period q => ((2 * ν * p.1).toNNReal, p.2)) :=
          (continuous_real_toNNReal.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd
        exact Continuous.comp
          (g := fun p => heatOperator period q p.1 p.2)
          (f := fun p : ℝ × SobolevSpace period q => ((2 * ν * p.1).toNNReal, p.2))
          (heatOperator_joint_continuous period q) hp) ν) hp

/-- The ordinary, actual Sobolev heat Duhamel integral. -/
def duhamel {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) : SobolevSpace period q :=
  ∫ s in (0 : ℝ)..t, heatFlow period q ν (t - s) (extendPath T hT f s)

/-- A fixed-interval heat integral whose L² derivative can be taken under the integral sign. -/
def fullDuhamel {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) : SobolevSpace period q :=
  ∫ s in (0 : ℝ)..T, heatFlow period q ν (t - s) (extendPath T hT f s)

/-- The actual parameter derivative of the full heat integrand away from its measure-zero diagonal. -/
def derivativeIntegrand {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t s : ℝ) : LiftL2 period :=
  (Iic t).indicator (fun s => ν • laplacianEvaluation period q hq
    (heatFlow period q ν (t - s) (extendPath T hT f s))) s

/-- Differentiation under the actual Bochner integral gives the L² derivative of the fixed-interval heat convolution. -/
theorem fullDuhamel_value_hasDerivAt {q} hq ν (hν : 0 < ν)
    T hT (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) t :
    HasDerivAt (fun r => value period (fullDuhamel period ν T hT f r))
      (∫ s in Ioc 0 T, derivativeIntegrand period hq ν T hT f t s) t := by
  have hA (r : ℝ) : AEStronglyMeasurable
      (fun s => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
      (volume.restrict (Ioc 0 T)) :=
    ((valueOperator period q).continuous.comp (shiftedHeat_continuous period ν T hT f r)).aestronglyMeasurable
  rw [(show (fun r => value period (fullDuhamel period ν T hT f r)) =
      fun r => ∫ s in Ioc 0 T, value period (heatFlow period q ν (r - s) (extendPath T hT f s)) by
      funext r
      exact (fun {q : ℕ} (ν T : ℝ) hT
        f t ↦ show value period (fullDuhamel period ν T hT f t) =
          ∫ s in Ioc 0 T, value period (heatFlow period q ν (t - s) (extendPath T hT f s)) by
          change (valueOperator period q) (∫ s in (0 : ℝ)..T,
            heatFlow period q ν (t - s) (extendPath T hT f s)) = _
          rw [← (valueOperator period q).intervalIntegral_comp_comm ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 T),
              intervalIntegral.integral_of_le hT]
          rfl) ν T hT f r)]
  exact ((hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := fun _ => 4 * ν * ‖f‖)
      (μ := volume.restrict (Ioc 0 T)) univ_mem (Eventually.of_forall hA) (show Integrable (fun s => value period (heatFlow period q ν (t - s) (extendPath T hT f s)))
        (volume.restrict (Ioc 0 T)) by
          apply Integrable.of_bound (hA t) ‖f‖
          exact Eventually.of_forall fun s =>
            (value_norm_le period _).trans ((heatOperator_bound period _ _).trans (extendPath_norm_le T hT f s)))
      ((fun {q : ℕ} hq (ν T : ℝ) hT
        (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) t ↦ show AEStronglyMeasurable (derivativeIntegrand period hq ν T hT f t) (volume.restrict (Ioc 0 T)) by
          exact (((laplacianEvaluation period q hq).continuous.comp (shiftedHeat_continuous period ν T hT f t)).const_smul ν : Continuous (fun s => ν • laplacianEvaluation period q hq
              (heatFlow period q ν (t - s) (extendPath T hT f s)))).aestronglyMeasurable.indicator measurableSet_Iic) hq ν T hT f t)
      (Eventually.of_forall fun s => ((fun {q : ℕ} hq ν (hν : 0 < ν)
        T hT f r ↦ show LipschitzWith (Real.nnabs (4 * ν * ‖f‖))
          (fun t => value period (heatFlow period q ν (t - r) (extendPath T hT f r))) by
          apply LipschitzWith.of_dist_le_mul
          intro s t
          rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ 4 * ν * ‖f‖)]
          have h := heatFlow_value_norm_sub_le period hq ν hν (extendPath T hT f r) (s - r) (t - r)
          rw [show (s - r) - (t - r) = s - t by ring] at h
          exact h.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (extendPath_norm_le T hT f r) (by positivity : 0 ≤ 4 * ν)) (abs_nonneg _))) hq ν hν T hT f s).lipschitzOnWith)
      (integrable_const _) (show ∀ᵐ s ∂volume.restrict (Ioc 0 T),
        HasDerivAt (fun r => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
          (derivativeIntegrand period hq ν T hT f t s) t by
          have hne : ∀ᵐ s ∂volume.restrict (Ioc 0 T), s ≠ t :=
            compl_mem_ae_iff.2 (measure_singleton _)
          exact hne.mono fun s hs => (fun {q : ℕ} hq ν (hν : 0 < ν)
            T hT f
            (t s : ℝ) (hst : s ≠ t) ↦ show HasDerivAt (fun r => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
              (derivativeIntegrand period hq ν T hT f t s) t by
              rcases lt_or_gt_of_ne hst with hst | hts
              · have hd := (heatFlow_value_hasDerivAt period hq ν hν (extendPath T hT f s) (t - s) (sub_pos.2 hst)).scomp t
                      ((hasDerivAt_id t).sub_const s)
                simpa [derivativeIntegrand, indicator, mem_Iic, hst.le, ite_true, one_smul, Function.comp_def, id_eq] using hd
              · have hd := ((fun {q : ℕ} ν (hν : 0 < ν)
                      u t (ht : t < 0) ↦ show HasDerivAt (fun s => value period (heatFlow period q ν s u)) 0 t by
                      apply (hasDerivAt_const t (value period u)).congr_of_eventuallyEq
                      filter_upwards [Iio_mem_nhds ht] with s hs
                      rw [heatFlow_nonpositive period ν hν s hs.le]) ν hν (extendPath T hT f s) (t - s) (sub_neg.2 hts)).scomp t
                      ((hasDerivAt_id t).sub_const s)
                simpa [derivativeIntegrand, indicator, mem_Iic, not_le.2 hts, ite_false, smul_zero, Function.comp_def, id_eq] using hd) hq ν hν T hT f t s hs)).2)

end EulerDuhamelDifferentiation
