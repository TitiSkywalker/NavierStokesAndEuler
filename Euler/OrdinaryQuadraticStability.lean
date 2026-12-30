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

/-! The scalar comparison lemma with genuine one-sided endpoint derivatives. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Real

theorem quadratic_stability_within (X X' : ℝ → ℝ) (C ε T : ℝ)
    (hC : 0 < C) (hε : 0 < ε) (_hT : 0 ≤ T)
    (hsmall : 2*ε*exp (3*C*T) ≤ 1/2)
    (hcont : ContinuousOn X (Icc 0 T)) (hinit : X 0 ≤ ε)
    (hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Icc 0 T) t)
    (hineq : ∀ t ∈ Ico 0 T, X' t ≤ C*(X t+(X t)^2)) :
    ∀ t ∈ Icc 0 T, X t ≤ 2*ε*exp (3*C*T) := by
  let F : ℝ → ℝ := fun t => 2*ε*exp (3*C*t)
  have hF (t : ℝ) : HasDerivAt F (3*C*F t) t := by
    have hh := ((hasDerivAt_id t).const_mul (3*C)).exp.const_mul (2*ε)
    simp only [id_eq] at hh
    change HasDerivAt (fun s => 2*ε*exp (3*C*s)) (3*C*(2*ε*exp (3*C*t))) t
    exact hh.congr_deriv (by ring)
  have hFp (t : ℝ) : 0 < F t := by dsimp [F]; positivity
  have hbound : ∀ t ∈ Icc 0 T, X t ≤ F t := by
    apply image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun t ht => (hder t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    · simpa only [F,mul_zero,exp_zero,mul_one] using (hinit.trans (by linarith : ε ≤ 2*ε))
    · exact hF
    · intro t ht he
      have hFt : F t ≤ 1/2 := by
        calc
          F t ≤ 2*ε*exp (3*C*T) := by dsimp [F]; gcongr; exact ht.2.le
          _ ≤ _ := hsmall
      have hb := hineq t ht
      rw [he] at hb
      have hfsq : (F t)^2 ≤ F t := by nlinarith [hFp t]
      have hh := mul_le_mul_of_nonneg_left hfsq hC.le
      linarith [mul_pos hC (hFp t)]
  intro t ht
  apply (hbound t ht).trans
  dsimp [F]
  gcongr
  exact ht.2

end EulerOrdinarySobolev
