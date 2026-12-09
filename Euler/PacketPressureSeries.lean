module

public import Euler.PacketGeometryPressureCosts
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-! The pressure and initial-gradient costs allow one common scale choice
with any finite collection of the other source costs. Their finite partial
sums control the actual low-bound increments. -/

noncomputable section

namespace EulerPacketPressureScale

open Real Filter EulerScale EulerPacketSourceScales EulerPacketSourceScaleBounds
  EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence EulerPacketGeometryLowBounds
open scoped Topology

def goodCostSpec (CM : ℝ) (hCM : 0 ≤ CM) : CostSpec where
  d := 1
  B := 5
  N := 3
  a := 3
  b := 1
  c := 2
  C := 1+2*CM*goodRatio
  p := 0
  q := 0
  d_le_two := by norm_num
  a_nonneg := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := zero_lt_one
  C_pos := by positivity [goodRatio_pos]

theorem add_series {f g} {a b} (hf : SmallSeries f a) (hg : SmallSeries g b) :
    SmallSeries (fun n => f n+g n) (a+b) := by
  refine ⟨fun n => add_nonneg (hf.nonneg n) (hg.nonneg n),hf.summable.add hg.summable,?_⟩
  rw [hf.summable.tsum_add hg.summable]
  exact add_le_add hf.total_le hg.total_le

theorem finite_sum_le {f} {a} (hf : SmallSeries f a) N :
    ∑ n ∈ Finset.range N, f n ≤ a :=
  (hf.summable.sum_le_tsum (Finset.range N) (fun n _ => hf.nonneg n)).trans hf.total_le

/-- The added pressure costs share the stage index and base scale with
any finite list of the existing source costs. -/
theorem uniform_choice {ι} [Fintype ι] (s : ι → CostSpec)
    Cθ CM CMn CHn c (hθ : 0 ≤ Cθ) (hM : 0 ≤ CM) (hMn : 0 ≤ CMn) (hHn : 0 ≤ CHn) :
    ∃ J, 3 ≤ J ∧ ∀ η, 0 < η → ∃ X₀, 8 ≤ X₀ ∧
      ∀ x, X₀ ≤ x 0 → (∀ n, x (n+1)=((J+n : ℕ) : ℝ)^2*x n) →
        (∀ i, SmallSeries ((s i).cost J x) η) ∧
        SmallSeries (badCost J Cθ CM CMn CHn c x) η ∧
        SmallSeries (2*CM*goodRatio*goodCost J x ·) η := by
  let t : Sum ι Bool → CostSpec
    | .inl i => s i
    | .inr false => goodCostSpec CM hM
    | .inr true => badCostSpec Cθ CM CMn CHn c hθ hM hMn hHn
  obtain ⟨J,hJ,hA⟩ := finite_uniform_choice t
  refine ⟨J,hJ,?_⟩
  intro η hη
  obtain ⟨X₀,hX₀,hX⟩ := hA η hη
  refine ⟨X₀,hX₀,?_⟩
  intro x hx0 hx
  have hxp := quadratic_growth_one_le J (by omega) x (by linarith only [hX₀,hx0]) hx
  have hs (i : Sum ι Bool) : SmallSeries ((t i).cost J x) η := by
    have hi := hX x hx0 hx i
    refine ⟨?_,hi.1,hi.2.1⟩
    intro n
    exact monomialCost_nonneg J (t i).d (t i).B (t i).a (t i).b (t i).c (t i).C
      (t i).p (t i).q x n (t i).C_pos.le (zero_le_one.trans (hxp n))
  refine ⟨fun i => hs (.inl i),hs (.inr true),?_⟩
  apply (hs (.inr false)).mono <;> intro n
  · have hg := goodRatio_pos.le
    have hc : 0 ≤ goodCost J x n := by unfold goodCost; positivity
    positivity
  · exact (fun J hJ CM hCM
      x n (hx : 0 ≤ x n) ↦ show 2*CM*goodRatio*goodCost J x n ≤ (goodCostSpec CM hCM).cost J x n by
        have hm := monomialCost_nonneg J 1 5 3 1 2 1 0 0 x n zero_le_one hx
        calc
          _ ≤ (1+2*CM*goodRatio)*monomialCost J 1 5 3 1 2 1 0 0 x n := by
            apply mul_le_mul (by linarith) (sourceGoodCost_bound J hJ x n hx) (show 0 ≤ goodCost J x n by unfold goodCost; positivity)
            positivity [goodRatio_pos]
          _ = _ := by
            simp [goodCostSpec,CostSpec.cost,monomialCost,pow_zero,mul_one,one_mul]) J hJ CM hM x n (zero_le_one.trans (hxp n))

/-- The same choice covers the literal initial polynomial frequency and
shear and every subsequent recursively constructed scale. -/
theorem literal_uniform_choice {ι} [Fintype ι] (s : ι → CostSpec) D
    Cθ CM CMn CHn c (hθ : 0 ≤ Cθ) (hM : 0 ≤ CM) (hMn : 0 ≤ CMn) (hHn : 0 ≤ CHn) :
    ∃ J, 3 ≤ J ∧ ∀ η, 0 < η → ∃ X₀, 8 ≤ X₀ ∧ ∀ X, X₀ ≤ X →
      X^1000 ≤ exp (X/((J-1 : ℕ) : ℝ)^7) ∧ X^D ≤ exp (X/((J-1 : ℕ) : ℝ)^4) ∧
      (∀ i, SmallSeries ((s i).cost J (scaleSequence J X)) η) ∧
      SmallSeries (badCost J Cθ CM CMn CHn c (scaleSequence J X)) η ∧
      SmallSeries (2*CM*goodRatio*goodCost J (scaleSequence J X) ·) η := by
  obtain ⟨J,hJ,hA⟩ := uniform_choice s Cθ CM CMn CHn c hθ hM hMn hHn
  refine ⟨J,hJ,?_⟩
  intro η hη
  obtain ⟨Y,hY,hy⟩ := hA η hη
  have hp : (0 : ℝ) < (J-1 : ℕ) := by exact_mod_cast (show 0 < J-1 by omega)
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 ((eventually_pow_le_exp 1000 (show 0 < ((J-1 : ℕ) : ℝ)^7 by positivity)).and
      (eventually_pow_le_exp D (show 0 < ((J-1 : ℕ) : ℝ)^4 by positivity)))
  refine ⟨max Y Z,hY.trans (le_max_left _ _),?_⟩
  intro X hX
  have hs := hy (scaleSequence J X) ((le_max_left Y Z).trans hX) (scaleSequence_succ J X)
  have hb := hZ X ((le_max_right Y Z).trans hX)
  exact ⟨hb.1,hb.2,hs.1,hs.2.1,hs.2.2⟩

end EulerPacketPressureScale
