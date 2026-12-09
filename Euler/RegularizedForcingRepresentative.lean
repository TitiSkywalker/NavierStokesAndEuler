module

public import Euler.TimeForcingRepresentative
public import Euler.RegularizedEnergyFamily
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude

@[expose] public section

/-! Literal almost-everywhere representatives of the limiting actual word forcing. -/

noncomputable section

namespace EulerRegularizedForcingRepresentative

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerMildTopWord
  EulerRegularizedForcingWord EulerRegularizedEnergyFamily EulerTimeFamily EulerTimeLp
  EulerVolterraConvolution EulerWeightedForcingTime EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The limiting word forcing has exactly the differentiated-source plus transport plus pressure representative. -/
theorem forcingWordTime_ae {q m} hm w T hT
    A
    G
    U F P :
    (forcingWordTime period hm w T hT A G U F P : ℝ → LiftL2 period) =ᵐ[timeMeasure T]
      fun t => word period (F t) hm w + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w (U t)) +
        G (projIcc 0 T hT t) (word period (P t) hm w) := timeLinearForcing_ae T hT
    (wordOperator period (⟨⟨m,Nat.lt_succ_of_le hm⟩,w⟩ : SobolevWord (q+1)))
    (boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w) A G U F P

/-- The limiting finite family has its literal actual word forcing at every component almost everywhere. -/
theorem forcingFamilyTime_ae {α β} [Fintype β] {q}
    d w hd
    T hT
    A
    G
    U F P (i : α) :
    (forcingFamilyTime period d w hd T hT A G U F P i : ℝ → β → LiftL2 period) =ᵐ[timeMeasure T]
      fun t j => word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1+d i j ≤ 2+q) (w i j) (U t)) +
        G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j)) := by
  filter_upwards [familyTime_ae T (fun j => forcingWordTime period (hd i j) (w i j) T hT A G U F P),
    ae_all_iff.2 (fun j => forcingWordTime_ae period (hd i j) (w i j) T hT A G U F P)] with t h1 h2
  change familyTime T _ t = _
  simp only [h1]
  exact funext h2

/-- The limiting weighted forcing is the genuine finite sum of norms of the literal differentiated PDE forcing. -/
theorem weighted_forcing_ae {α β} [Fintype α] [Fintype β] {q}
    (d : α → β → ℕ) w hd
    T hT weights
    A
    G
    U F P :
    (weightedForcingTime T hT weights (forcingFamilyTime period d w hd T hT A G U F P) : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t => ∑ i, extendPath T hT (weights i) t * familyNorm (fun j =>
        word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
          (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1+d i j ≤ 2+q) (w i j) (U t)) +
          G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j))) := by
  filter_upwards [weightedForcingTime_ae T hT weights (forcingFamilyTime period d w hd T hT A G U F P),
    ae_all_iff.2 (forcingFamilyTime_ae period d w hd T hT A G U F P ·)] with t h1 h2
  simp only [h1]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun v =>
    extendPath T hT (weights i) t * familyNorm v) (h2 i))

end EulerRegularizedForcingRepresentative
