module

public import Euler.ContinuousPathCalculus
public import Euler.TimeH1Reconstruction
public import Euler.TransverseEndpointBounds
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Euler.CoerciveEndpointBounds
open Real

@[expose] public section

/-! Uniform-time polynomial bounds from an actual L² value and generator derivative. -/

noncomputable section


namespace EulerTimeH1GeneratorBounds

open Set ContinuousLinearMap EulerTimeLp EulerTimeH1Reconstruction
  EulerVolterraConvolution EulerTimeLpCoefficientMap EulerContinuousTimeIntegral
  EulerCoerciveEndpointBounds

variable {U E V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (T : ℝ) (hT : 0 ≤ T)

/-- Reconstruct from the L² value and its prescribed generator derivative. -/
def generatorTrace (B : C(Icc (0 : ℝ) T, U →L[ℝ] U)) :
    TimeLp T U →L[ℝ] C(Icc (0 : ℝ) T, U) :=
  valuePart T hT + (derivativePart T hT).comp (timeMultiplier T hT B)

def traceCost (T b : ℝ) : ℝ := (1+T) * (T⁻¹ + 2*b)

theorem sqrt_le_one_add (hT : 0 ≤ T) : sqrt T ≤ 1+T := by
  linarith only [sq_sqrt hT, sqrt_nonneg T, sq_nonneg (sqrt T-1)]

theorem generatorTrace_norm_le (hTpos : 0 < T)
    (B : C(Icc (0 : ℝ) T, U →L[ℝ] U)) b (hB : ‖B‖ ≤ b) :
    ‖generatorTrace T hT B‖ ≤ traceCost T b := by
  have hb := (show 0 ≤ ‖B‖ by positivity).trans hB
  have hn := (norm_add_le (valuePart (E := U) T hT)
    ((derivativePart T hT).comp (timeMultiplier T hT B))).trans
      (add_le_add (valuePart_norm_le (E := U) T hTpos)
        ((opNorm_comp_le _ _).trans
          (mul_le_mul (derivativePart_norm_le (E := U) T hTpos) ((timeMultiplier_norm T hT B).trans hB)
            (norm_nonneg _) (by positivity))))
  change ‖generatorTrace T hT B‖ ≤ _ at hn
  apply hn.trans
  calc
    (T⁻¹*sqrt T)+(2*sqrt T)*b = sqrt T * (T⁻¹+2*b) := by ring
    _ ≤ (1+T)*(T⁻¹+2*b) := mul_le_mul_of_nonneg_right (sqrt_le_one_add T hT) (by positivity)

theorem transportedTrace_norm_le (hTpos : 0 < T)
    (Q : C(Icc (0 : ℝ) T, U →L[ℝ] E))
    B (S : V →L[ℝ] TimeLp T U)
    q b s (hQ : ‖Q‖ ≤ q) (hB : ‖B‖ ≤ b) (hS : ‖S‖ ≤ s) :
    ‖(multiplier Q).comp ((generatorTrace T hT B).comp S)‖ ≤ q * traceCost T b * s := by
  have hA := generatorTrace_norm_le T hT hTpos B b hB
  exact ((opNorm_comp_le _ _).trans (mul_le_mul ((multiplier_norm Q).trans hQ) ((opNorm_comp_le (generatorTrace T hT B) S).trans
      (mul_le_mul hA hS (norm_nonneg _) ((show 0 ≤ ‖generatorTrace T hT B‖ by positivity).trans hA)))
    (norm_nonneg _) ((show 0 ≤ ‖Q‖ by positivity).trans hQ))).trans_eq (by ring)

theorem transportedTrace_sub_norm_le (hTpos : 0 < T)
    (Q P : C(Icc (0 : ℝ) T, U →L[ℝ] E))
    B B' (S S' : V →L[ℝ] TimeLp T U)
    q b s δq δb δs (hP : ‖P‖ ≤ q) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (hS : ‖S‖ ≤ s) (hδq : ‖Q-P‖ ≤ δq) (hδb : ‖B-B'‖ ≤ δb) (hδs : ‖S-S'‖ ≤ δs) :
    ‖(multiplier Q).comp ((generatorTrace T hT B).comp S) -
      (multiplier P).comp ((generatorTrace T hT B').comp S')‖ ≤
      δq * traceCost T b * s + q * (2*(1+T)*δb*s + traceCost T b*δs) := by
  have hA := generatorTrace_norm_le T hT hTpos B b hB
  have ht0 := (show 0 ≤ ‖generatorTrace T hT B‖ by positivity).trans hA
  have hδt := ((show ‖generatorTrace T hT B - generatorTrace T hT B'‖ ≤ 2*(1+T)*‖B-B'‖ by
      rw [(show generatorTrace T hT B - generatorTrace T hT B' =
          (derivativePart T hT).comp (timeMultiplier T hT B-timeMultiplier T hT B') by
          unfold generatorTrace
          simp only [comp_sub]
          abel)]
      apply ((opNorm_comp_le _ _).trans (mul_le_mul
        (derivativePart_norm_le (E := U) T hTpos)
        (EulerTransverseEndpointBounds.multiplier_sub_norm_le T hT B B')
        (norm_nonneg _) (by positivity))).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sqrt_le_one_add T hT) (by norm_num)) (by positivity))).trans
    (mul_le_mul_of_nonneg_left hδb (by positivity))
  apply ((norm_comp_sub_le _ _ _ _).trans
    (add_le_add (mul_le_mul (((show ‖multiplier Q - multiplier P‖ ≤ ‖Q-P‖ by
        change ‖EulerContinuousPathCalculus.coefficientMap Q -
          EulerContinuousPathCalculus.coefficientMap P‖ ≤ _
        simp only [← map_sub]
        exact multiplier_norm (Q-P))).trans hδq) ((opNorm_comp_le (generatorTrace T hT B) S).trans
            (mul_le_mul hA hS (norm_nonneg _) ht0))
      (norm_nonneg _) ((show 0 ≤ ‖Q-P‖ by positivity).trans hδq))
      (mul_le_mul ((multiplier_norm P).trans hP) ((norm_comp_sub_le (generatorTrace T hT B) (generatorTrace T hT B') S S').trans
          (add_le_add (mul_le_mul hδt hS (norm_nonneg _) ((show 0 ≤ ‖generatorTrace T hT B - generatorTrace T hT B'‖ by positivity).trans hδt))
            (mul_le_mul (generatorTrace_norm_le T hT hTpos B' b hB') hδs (norm_nonneg _) ht0))) (norm_nonneg _) ((show 0 ≤ ‖P‖ by positivity).trans hP)))).trans_eq
  ring

end EulerTimeH1GeneratorBounds
