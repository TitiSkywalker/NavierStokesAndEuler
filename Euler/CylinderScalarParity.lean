module
public import Euler.CylinderScalarClassical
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
import Euler.AnglePrimitiveParity
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The normalized scalar angular primitive converts joint odd parity to even parity. -/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerAngleMeanZeroPrimitive

variable (P : ℝ) [Fact (0 < P)] (f : LiftDomain P → ℝ) (hf : Continuous f)
  (hmean : ∀ y, (∫ s in (0 : ℝ)..P, f (y,(s : AddCircle P))) = 0)

theorem classicalPrimitive_joint_even
    (hodd : ∀ y θ, f (-y,((-θ : ℝ) : AddCircle P)) = -f (y,(θ : AddCircle P)))
    (y : Space) (θ : ℝ) :
    classicalPrimitive P f hf hmean (-y,((-θ : ℝ) : AddCircle P)) =
      classicalPrimitive P f hf hmean (y,(θ : AddCircle P)) := by
  rw [classicalPrimitive_cover,classicalPrimitive_cover]
  have he : (fun s : ℝ => f (-y,(s : AddCircle P))) = fun s => -f (y,((-s : ℝ) : AddCircle P)) := by
    funext s
    simpa only [neg_neg] using hodd y (-s)
  rw [he,primitive_reflection P (Fact.out : 0 < P).ne'
    (fun s : ℝ => f (y,(s : AddCircle P)))
    (hf.comp (continuous_const.prodMk (AddCircle.continuous_mk' P)))
    (scalarAngle_periodic P f y) (hmean y)]
  simp only [neg_neg]

end EulerCylinderScalarPrimitive
