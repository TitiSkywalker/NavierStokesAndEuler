module

public import Euler.ParentRenewalPrefix
public import Euler.ParentRenewalScaleCosts
public import Euler.BaseFirstPacketScales
public import Euler.NormalPacketFrequencyGuards
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra

@[expose] public section

/-! A single scale choice for the first packet and every normal stage.
The record contains only numerical inequalities and convergent series;
it does not assume the existence of a packet or of a future frame. -/

noncomputable section

namespace EulerPacketInductionScales

open Real Filter EulerScale EulerBaseDatum EulerPacketLowConstants
  EulerPacketBaseGuardScales EulerPacketSourceScaleChoice
  EulerPacketSourceScaleSequence EulerPacketSourceScaleActual
  EulerPacketSourceScaleGuards EulerPacketUniformFrequencyScales
  EulerPacketSourceFrequency EulerPacketPressureScale EulerParentRenewalScale
  EulerPacketMovingFrame EulerTransverseActivationSelection EulerMeanHarmonic
open scoped Topology

def geometryConstant : ℝ := neighborStabilityConstant*frameConstant^2

theorem geometryConstant_one : 1 ≤ geometryConstant := one_le_mul_of_one_le_of_one_le (show 1 ≤ neighborStabilityConstant by linarith only [neighborStabilityConstant_ge]) (one_le_pow₀ frame_properties.1)

def activationMargin : ℝ :=
  1/(32*(activationConstant gradientConstant hessianConstant+1))

theorem activationMargin_pos : 0 < activationMargin := by
  unfold activationMargin activationConstant
  positivity [hessian_nonneg]

theorem activationMargin_small :
    16*(activationConstant gradientConstant hessianConstant+1)*activationMargin ≤ 1 := by
  have hp : 0 < activationConstant gradientConstant hessianConstant+1 := by
    unfold activationConstant
    positivity [hessian_nonneg]
  unfold activationMargin
  field_simp
  linarith only [hp]

def correctionCostSpec : CostSpec where
  d := 1
  B := 3
  N := 2
  a := 2
  b := 1/4
  c := 0
  C := 1
  p := 0
  q := 0
  d_le_two := by norm_num
  a_nonneg := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := by norm_num
  C_pos := zero_lt_one

def extraCost : Sum Unit Bool → CostSpec
  | .inl _ => EulerNormalPacketParameters.frequencySpec 4
  | .inr false => activationCostSpec frameConstant frame_properties.1
  | .inr true => correctionCostSpec

def initialIncrement (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  badCost J 4 gradientConstant gradientConstant hessianConstant 80 (scaleSequence J X) n+
    (frequency J X n)^(-(1/4 : ℝ))

def pressureIncrement (J : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  2*gradientConstant*EulerPacketGeometryLowBounds.goodRatio*goodCost J (scaleSequence J X) n+
    initialIncrement J X n

structure Scales (c B : ℝ) where
  J : ℕ
  D : ℕ
  X : ℝ
  δ : ℝ
  stage_large : 3 ≤ J
  base_power : 2000 ≤ D
  x_large : 8 ≤ X
  delta_pos : 0 < δ
  delta_small : δ ≤ 1/16
  delta_activation : δ ≤ activationMargin
  delta_geometry : 1000000*geometryConstant*δ ≤ 1
  actual : ActualBounds J D 4 c X δ
  first : FirstScaleGuards J D X
  normal_frequency : ∀ n, UniversalFrequency (frequency J X n)
  previous_floor : ∀ n, B ≤ previousFrequency J D X n
  frequency_series : SmallSeries
    ((EulerNormalPacketParameters.frequencySpec 4).cost J (scaleSequence J X)) δ
  activation_series : SmallSeries
    ((activationCostSpec frameConstant frame_properties.1).cost J (scaleSequence J X)) δ
  correction_series : SmallSeries (fun n => (frequency J X n)^(-(1/4 : ℝ))) δ
  bad_series : SmallSeries
    (badCost J 4 gradientConstant gradientConstant hessianConstant 80 (scaleSequence J X)) δ
  good_series : SmallSeries
    (fun n => 2*gradientConstant*EulerPacketGeometryLowBounds.goodRatio*
      goodCost J (scaleSequence J X) n) δ
  renewal_series : SmallSeries (renewalCost J D 4 c frameConstant X) (1/4)
  time_small : baseHorizon J X ≤ 1
  localized : baseGuardCost J (initialCoefficientCost+1) (initialCoefficientCost+1)
    gradientConstant boundaryLocalizationC2 X ≤ 1/2

theorem exists_scales c B (hc : 0 ≤ c) : Nonempty (Scales c B) := by
  obtain ⟨D,hD,hL⟩ := (show ∃ D : ℕ, 2000 ≤ D ∧
      (firstFrequencyPower : ℝ) < (D : ℝ)*(theta/100) by
      obtain ⟨d,hd⟩ := exists_nat_gt ((firstFrequencyPower : ℝ)/(theta/100))
      refine ⟨max 2000 d,le_max_left _ _,?_⟩
      apply (div_lt_iff₀ (show 0 < theta/100 by norm_num [theta])).1
      exact hd.trans_le (by exact_mod_cast (le_max_right 2000 d)))
  obtain ⟨J,hJ,hI⟩ := EulerPacketCommonScaleChoice.exists_common_guards extraCost D
    (by omega) 4 c geometryConstant gradientConstant gradientConstant hessianConstant 80
    (by norm_num) hc geometryConstant_one gradient_nonneg gradient_nonneg hessian_nonneg
  let η : ℝ := min (1/16) (min activationMargin
    (min (1/(1000000*geometryConstant)) (1/(8*(1+errorConstant frameConstant)))))
  obtain ⟨X₀,δ,hX₀,hδ,hδη,hδhalf,hN⟩ := hI η (show 0 < η by
      dsimp only [η]
      positivity [activationMargin_pos,geometryConstant_one,errorConstant_nonneg frameConstant])
  obtain ⟨X,hE,hG,hF,hB,hC,hM,hH⟩ := (show ∀ᶠ X in atTop,
      X₀ ≤ X ∧ 48000 ≤ X ∧ FirstScaleGuards J D X ∧
      (∀ n, UniversalFrequency (frequency J X n)) ∧
      (∀ n, B ≤ previousFrequency J D X n) ∧
      baseHorizon J X ≤ 1 ∧
      baseGuardCost J (initialCoefficientCost+1) (initialCoefficientCost+1)
        gradientConstant boundaryLocalizationC2 X ≤ 1/2 by
      filter_upwards [eventually_ge_atTop X₀,eventually_ge_atTop (48000 : ℝ),
        eventually_firstScaleGuards J (by omega) D hD hL,
        eventually_all_frequency J (by omega) UniversalFrequency universal_frequency_eventually,
        (tendsto_pow_atTop (by omega) : Tendsto (fun X => X^D) atTop atTop).eventually (eventually_ge_atTop B),
        eventually_all_frequency J (by omega) (B ≤ ·) (eventually_ge_atTop B),
        eventually_base_guards J (by omega) (initialCoefficientCost+1) (initialCoefficientCost+1)
          gradientConstant boundaryLocalizationC2 1 zero_lt_one]
        with X hE hG hF hB hC hK hb
      refine ⟨hE,hG,hF,hB,?_,hb.2.2.1,hb.2.2.2.2.2⟩
      intro n
      cases n with
      | zero => exact hC
      | succ n => exact hK n).exists
  have hA := hN X hE
  have hX : 8 ≤ X := hX₀.trans hE
  refine ⟨{
    J := J, D := D, X := X, δ := δ,
    stage_large := hJ, base_power := hD, x_large := hX, delta_pos := hδ,
    delta_small := hδη.trans (min_le_left _ _ : η ≤ 1/16), delta_activation := hδη.trans ((min_le_right _ _).trans (min_le_left _ _) : η ≤ activationMargin),
    delta_geometry := (show 1000000*geometryConstant*δ ≤ 1 by
        linarith only [((le_div_iff₀ (show 0 < 1000000*geometryConstant by positivity [geometryConstant_one])).1 (hδη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) : η ≤ 1/(1000000*geometryConstant))))]), actual := hA.1, first := hF,
    normal_frequency := hB, previous_floor := hC,
    frequency_series := hA.2.1 (Sum.inl ()),
    activation_series := hA.2.1 (Sum.inr false),
    correction_series := (show SmallSeries (fun n => (frequency J X n)^(-(1/4 : ℝ))) δ by
        have hh := hA.2.1 (Sum.inr true)
        change SmallSeries (correctionCostSpec.cost J (scaleSequence J X)) δ at hh
        convert hh using 1
        funext n
        exact ((fun J X n ↦ show correctionCostSpec.cost J (scaleSequence J X) n =
            (frequency J X n)^(-(1/4 : ℝ)) by
            simp only [correctionCostSpec,CostSpec.cost,EulerPacketSourceScaleBounds.monomialCost,
              pow_zero,mul_one,one_mul,zero_mul,add_zero,frequency,← exp_mul,rpow_ofNat]
            congr 1
            ring) J X n).symm), bad_series := hA.2.2.1,
    good_series := hA.2.2.2.1,
    renewal_series := renewal_series_small (by omega) (by linarith only [hX]) hδ.le
      (by norm_num) hA.1 (by norm_num; exact hG) (show 2*(1+errorConstant frameConstant)*δ ≤ 1/4 by
          linarith only [((le_div_iff₀ (show 0 < 8*(1+errorConstant frameConstant) by positivity [errorConstant_nonneg frameConstant])).1 (hδη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) : η ≤ 1/(8*(1+errorConstant frameConstant)))))]),
    time_small := hM, localized := hH }⟩

namespace Scales

variable {c B : ℝ} (S : Scales c B)

theorem initial_series : SmallSeries (initialIncrement S.J S.X) (2*S.δ) := by
  convert (add_series S.bad_series S.correction_series) using 1
  · rfl
  · ring

theorem pressure_series : SmallSeries (pressureIncrement S.J S.X) (3*S.δ) := by
  convert (add_series S.good_series S.initial_series) using 1
  · rfl
  · ring

theorem stage a β n
    (ha : 1/2 ≤ a n) (ha2 : a n ≤ 2)
    (hβ : 1/2 ≤ β n*(scaleSequence S.J S.X n)^2)
    (hβ2 : β n*(scaleSequence S.J S.X n)^2 ≤ 2) :
    StageGuards S.J S.D 4 c S.X geometryConstant a β n :=
  EulerParentRenewalPrefix.stage_guards_at S.J S.D S.stage_large 4 c S.X geometryConstant S.δ
    (by norm_num) S.x_large geometryConstant_one (S.delta_small.trans (by norm_num))
    S.delta_geometry S.actual a β n ha ha2 hβ hβ2

end Scales
end EulerPacketInductionScales
