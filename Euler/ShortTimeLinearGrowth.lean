module
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.BoxIntegral.Partition.Tagged
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Sets.VietorisTopology
import Batteries.Lean.Expr
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.BoxIntegral.Partition.Split
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Seq.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Majorized
import Mathlib.Tactic.Echelon.Core
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! A short-interval estimate for actual differentiable trajectories.
The proof uses the supremum norm and the mean value inequality, so the
constant is two under the stated smallness condition. -/

noncomputable section

namespace EulerShortTimeLinearGrowth

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_le_two (T L : ℝ) (hL : 0 ≤ L)
    (f f' : ℝ → E)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (f' t) (Icc (0 : ℝ) T) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, ‖f' t‖ ≤ L*‖f t‖)
    (hshort : L*T ≤ 1/2)
    (s t : Icc (0 : ℝ) T) (hst : s ≤ t) :
    ‖f t‖ ≤ 2*‖f s‖ := by
  have hT : 0 ≤ T := s.property.1.trans s.property.2
  have hsub : Icc (s : ℝ) T ⊆ Icc (0 : ℝ) T :=
    fun _ hr => ⟨s.property.1.trans hr.1,hr.2⟩
  have hd' (r : ℝ) (hr : r ∈ Icc (s : ℝ) T) :
      HasDerivWithinAt f (f' r) (Icc (s : ℝ) T) r :=
    (hd r (hsub hr)).mono hsub
  have hc : ContinuousOn f (Icc (s : ℝ) T) :=
    fun r hr => (hd' r hr).continuousWithinAt
  let V : C(Icc (s : ℝ) T,E) :=
    ⟨fun r => f r,continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hnorm (r : ℝ) (hr : r ∈ Icc (s : ℝ) T) : ‖f' r‖ ≤ L*‖V‖ :=
    (hb r (hsub hr)).trans
      (mul_le_mul_of_nonneg_left (V.norm_coe_le_norm ⟨r,hr⟩) hL)
  have hpoint (u : Icc (s : ℝ) T) :
      ‖V u‖ ≤ ‖f s‖+(L*T)*‖V‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L*‖V‖)
      hd' hnorm (convex_Icc (s : ℝ) T) (show (s : ℝ) ∈ Icc (s : ℝ) T from
        ⟨le_rfl,s.property.2⟩) u.property
    have hdist : ‖(u : ℝ)-(s : ℝ)‖ ≤ T := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u.property.1)]
      linarith [s.property.1,u.property.2]
    have hdiff : ‖f u-f s‖ ≤ (L*T)*‖V‖ :=
      hh.trans ((mul_le_mul_of_nonneg_left hdist (mul_nonneg hL (norm_nonneg V))).trans_eq
        (by ring))
    calc
      ‖V u‖ = ‖(f u-f s)+f s‖ := by simp only [sub_add_cancel]; rfl
      _ ≤ ‖f u-f s‖+‖f s‖ := norm_add_le _ _
      _ ≤ (L*T)*‖V‖+‖f s‖ := add_le_add hdiff le_rfl
      _ = ‖f s‖+(L*T)*‖V‖ := add_comm _ _
  have hV : ‖V‖ ≤ ‖f s‖+(L*T)*‖V‖ :=
    (ContinuousMap.norm_le V (by positivity)).mpr hpoint
  have hsmall := mul_le_mul_of_nonneg_right hshort (norm_nonneg V)
  have hV' : ‖V‖ ≤ 2*‖f s‖ := by linarith
  exact (V.norm_coe_le_norm ⟨t,hst,t.property.2⟩).trans hV'

end EulerShortTimeLinearGrowth
