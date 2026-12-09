module

public import Euler.SobolevTransportCommutator
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Lean.Meta.Tactic.NormCast
public import Euler.LowerTransportSource
open Finset

@[expose] public section

/-! The fixed-base transport commutator estimate with only H⁶ velocity norms. -/

noncomputable section

namespace EulerBaseTransportL2

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev EulerMetricTransport EulerTransportDerivatives
  EulerH6Nonlinear EulerVectorCylinder EulerBaseTransportCommutator EulerExternalTransportCommutator
  EulerFunctionalVelocity EulerMixedH5Product
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The base transport constant depends only on the fixed Sobolev index and cylinder period. -/
def baseTransportConstant : ℝ := (4*63*5460*1365 : ℝ)*mixedConstant period

theorem baseTransportConstant_nonneg : 0 ≤ baseTransportConstant period :=
  mul_nonneg (by norm_num) (mixedConstant_nonneg period)

/-- The literal transport commutator through six base derivatives is in L² and bounded using only the two H⁶ norms. -/
theorem transport_base_L2 {n} (hn : n ≤ 6) (w : Fin n → Fin 4)
    L (hL : ∀ i, ‖L i‖ ≤ 1)
    f g
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a g) 2 (liftMeasure period)) :
    MemLp (transportCommutator period w (velocityMap L ∘ f) g) 2 (liftMeasure period) ∧
    (eLpNorm (transportCommutator period w (velocityMap L ∘ f) g) 2 (liftMeasure period)).toReal ≤
      baseTransportConstant period * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  let h := fun i => scalarCommutator period w (L i ∘ f) (fieldDerivative period (standardDirection i) g)
  have hs (i : Fin 4) := scalarCommutator_bound period hn w (L i ∘ f) (fieldDerivative period (standardDirection i) g)
    (postcomp_smooth period (L i) f hf) (fieldDerivative_smooth period _ g hg)
    (fun j hj a => postcomp_word_memLp period hj (L i) f hf (fun r _ b => hfL r b) a)
    (fun j _ a => derivative_all_memLp period g hgL i j a)
  rw [(show transportCommutator period w (velocityMap L ∘ f) g = ∑ i, h i by
      rw [transportCommutator_eq_sum period w (velocityMap L ∘ f) g (postcomp_smooth period (velocityMap L) f hf) hg]
      rfl)]
  refine ⟨memLp_finsetSum' univ (fun i _ => (hs i).1), ?_⟩
  exact ((fun {ι F : Type} [NormedAddCommGroup F] S
      (f : ι → LiftDomain period → F) (hf : ∀ i ∈ S, MemLp (f i) 2 (liftMeasure period)) ↦ show (eLpNorm (∑ i ∈ S, f i) 2 (liftMeasure period)).toReal ≤
        ∑ i ∈ S, (eLpNorm (f i) 2 (liftMeasure period)).toReal by
      have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun i hi => (hf i hi).eLpNorm_ne_top) : (∑ i ∈ S, eLpNorm (f i) 2 (liftMeasure period)) ≠ ⊤) (eLpNorm_sum_le (fun i hi => (hf i hi).aestronglyMeasurable) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      rw [ENNReal.toReal_sum (fun i hi => (hf i hi).eLpNorm_ne_top)] at h
      exact h) univ h (fun i _ => (hs i).1)).trans
    ((sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => (fun i ↦ show (eLpNorm (h i) 2 (liftMeasure period)).toReal ≤
      (63*5460*1365*mixedConstant period)*liftSobolevNorm period 6 f*liftSobolevNorm period 6 g by
        exact (hs i).2.trans ((mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (show (2 : ℝ)^n-1 ≤ 63 by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
            norm_num at h
            linarith) (mixedConstant_nonneg period)) ((fun i ↦ ((((fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
              (f : LiftDomain period → F) ↦ show gradientFiveNorm period f ≤ 5460*liftSobolevNorm period 6 f by
                exact (sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => derivative_H5_le_H6 period i f)).trans_eq (by simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)) (L i ∘ f)).trans (mul_le_mul_of_nonneg_left
              (postcomp_sobolevNorm_le period 6 (L i) (hL i) f hf (fun j _ a => hfL j a)) (by norm_num))) : gradientFiveNorm period (L i ∘ f) ≤ 5460*liftSobolevNorm period 6 f)) i) (gradientFiveNorm_nonneg period (L i ∘ f))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63) (mixedConstant_nonneg period))) (derivative_H5_le_H6 period i g) (liftSobolevNorm_nonneg period 5 _)
            (mul_nonneg (mul_nonneg (by norm_num) (mixedConstant_nonneg period))
              (mul_nonneg (by norm_num) (liftSobolevNorm_nonneg period 6 f)))).trans_eq (by ring))) i)).trans_eq (by simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold baseTransportConstant; ring))

end EulerBaseTransportL2
