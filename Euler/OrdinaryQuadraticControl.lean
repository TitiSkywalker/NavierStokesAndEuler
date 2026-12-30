module
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Lie.Basic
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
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
import Mathlib.Tactic.Algebra.AlgebraNF
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Corecursion
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Majorized
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.ReduceModChar.Ext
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

/-! A uniform short-time bound for a nonnegative genuine energy with
a quadratic differential upper bound. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set

theorem quadratic_energy_bound (T C : ℝ) (hT : 0 ≤ T)
    (X X' : ℝ → ℝ) (hX : ContinuousOn X (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ X t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (X' t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, X' t ≤ C*(1+X t)^2)
    (hC : 0 ≤ C) (hsmall : C*T ≤ (1+X 0)⁻¹/2)
    (t : ℝ) (ht : t ∈ Icc 0 T) : X t ≤ 2*X 0+1 := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hp (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < 1+X r := by linarith [hpos r hr]
  let f (r : ℝ) := (1+X r)⁻¹+C*r
  let f' (r : ℝ) := -(X' r)/(1+X r)^2+C
  have hc : ContinuousOn f (Icc 0 T) :=
    ((continuousOn_const.add hX).inv₀ (fun r hr => (hp r hr).ne')).add
      (continuous_const.mul continuous_id).continuousOn
  have hfd (r : ℝ) (hr : r ∈ Icc 0 T) : HasDerivWithinAt f (f' r) (Icc 0 T) r := by
    have hi := ((hd r hr).const_add 1).inv (hp r hr).ne'
    have hl := ((hasDerivAt_id r).const_mul C).hasDerivWithinAt (s := Icc 0 T)
    simpa only [f,id_eq,mul_one,Pi.inv_apply] using hi.fun_add hl
  have hfn (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ f' r := by
    have hdv : X' r/(1+X r)^2 ≤ C := (div_le_iff₀ (sq_pos_of_pos (hp r hr))).mpr (by
      simpa only using hb r hr)
    dsimp [f']
    rw [neg_div]
    linarith
  have hm : MonotoneOn f (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hc
      (fun r hr => (hfd r (interior_subset hr)).mono interior_subset)
      (fun r hr => hfn r (interior_subset hr))
  have hmono := hm hz ht ht.1
  dsimp [f] at hmono
  have hCt : C*t ≤ (1+X 0)⁻¹/2 :=
    (mul_le_mul_of_nonneg_left ht.2 hC).trans hsmall
  have hi : (1 : ℝ)/(2*(1+X 0)) ≤ 1/(1+X t) := by
    have he : (1 : ℝ)/(2*(1+X 0))=(1+X 0)⁻¹/2 := by
      rw [mul_comm 2,div_mul_eq_div_div,one_div]
    rw [he,one_div]
    linarith
  have hcross := (div_le_div_iff₀ (mul_pos (by norm_num) (hp 0 hz)) (hp t ht)).mp hi
  linarith

end EulerOrdinarySobolev
