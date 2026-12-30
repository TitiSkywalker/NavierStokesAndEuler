module
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.BoxIntegral.Partition.Tagged
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.UnitizationL1
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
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
public import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Sets.VietorisTopology
import Batteries.Lean.Expr
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.BoxIntegral.Partition.Split
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Bases
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Monotone.Odd
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basis
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.ReduceModChar.Ext
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.NumberTheory.Zsqrtd.Basic
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The actual supported subspace of ordinary spatial L²

Support is imposed on genuine Bochner L² functions by the closed kernel of
identity minus measurable-set projection. This gives a complete Hilbert space
for localized propagators and keeps the support restriction explicit.
-/

noncomputable section

namespace EulerLpSupportedSubspace

open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {α V : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set α) (hS : MeasurableSet S)

/-- The actual measurable-set cutoff on a Bochner L² function. -/
def cutoff (u : Lp V 2 μ) : Lp V 2 μ :=
  ((Lp.memLp u).indicator hS).toLp (S.indicator u)

omit [InnerProductSpace ℝ V] in
/-- Its representative is the literal indicator product. -/
theorem cutoff_ae (u : Lp V 2 μ) : cutoff μ S hS u =ᵐ[μ] S.indicator u :=
  ((Lp.memLp u).indicator hS).coeFn_toLp

omit [InnerProductSpace ℝ V] in
/-- Measurable-set projection is norm-decreasing. -/
theorem cutoff_norm (u : Lp V 2 μ) : ‖cutoff μ S hS u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoff_ae μ S hS u] with x hx
  rw [hx]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, norm_zero]
    exact norm_nonneg _

/-- The actual cutoff is linear. -/
def cutoffLinear : Lp V 2 μ →ₗ[ℝ] Lp V 2 μ where
  toFun := cutoff μ S hS
  map_add' u v := by
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS (u+v), cutoff_ae μ S hS u, cutoff_ae μ S hS v,
      Lp.coeFn_add u v, Lp.coeFn_add (cutoff μ S hS u) (cutoff μ S hS v)] with x huv hu hv ha hc
    simp only [Pi.add_apply] at ha hc
    rw [huv, hc, hu, hv]
    by_cases hs : x ∈ S
    · simp only [indicator_of_mem hs, ha]
    · simp only [indicator_of_notMem hs, add_zero]
  map_smul' r u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS (r • u), cutoff_ae μ S hS u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (cutoff μ S hS u)] with x hru hu ha hc
    simp only [Pi.smul_apply] at ha hc
    rw [hru, hc, hu]
    by_cases hs : x ∈ S
    · simp only [indicator_of_mem hs, ha]
    · simp only [indicator_of_notMem hs, smul_zero]

/-- The supported-set projection as a genuine bounded linear map. -/
def cutoffOperator : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (cutoffLinear μ S hS).mkContinuous 1 (fun u => by
    change ‖cutoff μ S hS u‖ ≤ (1 : ℝ)*‖u‖
    simpa only [one_mul] using cutoff_norm μ S hS u)

/-- The localized Hilbert subspace is a closed kernel. -/
def supportedSpace : Submodule ℝ (Lp V 2 μ) :=
  (ContinuousLinearMap.id ℝ (Lp V 2 μ) - cutoffOperator μ S hS).ker

/-- Membership is fixedness under actual measurable-set projection. -/
theorem mem_supportedSpace_iff (u : Lp V 2 μ) :
    u ∈ supportedSpace μ S hS ↔ u = cutoff μ S hS u := by
  change u - cutoff μ S hS u = 0 ↔ _
  exact sub_eq_zero

/-- Membership is exactly almost-everywhere vanishing outside the given set. -/
theorem mem_supportedSpace_ae (u : Lp V 2 μ) :
    u ∈ supportedSpace μ S hS ↔ ∀ᵐ x ∂μ, x ∉ S → u x = 0 := by
  rw [mem_supportedSpace_iff]
  constructor
  · intro hu
    have he : u =ᵐ[μ] S.indicator u := by
      conv_lhs => rw [hu]
      exact cutoff_ae μ S hS u
    filter_upwards [he] with x hx hs
    rw [hx, indicator_of_notMem hs]
  · intro hu
    apply Lp.ext
    filter_upwards [cutoff_ae μ S hS u, hu] with x hx ho
    rw [hx]
    by_cases hs : x ∈ S
    · exact (indicator_of_mem hs u).symm
    · rw [indicator_of_notMem hs]
      exact ho hs

/-- The support condition is closed in the actual L² norm. -/
theorem supportedSpace_closed : IsClosed (supportedSpace (V := V) μ S hS : Set (Lp V 2 μ)) :=
  (ContinuousLinearMap.id ℝ (Lp V 2 μ) - cutoffOperator μ S hS).isClosed_ker

instance [CompleteSpace V] : CompleteSpace (supportedSpace (V := V) μ S hS) :=
  (supportedSpace_closed μ S hS).completeSpace_coe

/-- Every cutoff output belongs to the supported subspace. -/
theorem cutoff_mem (u : Lp V 2 μ) : cutoff μ S hS u ∈ supportedSpace μ S hS := by
  apply (mem_supportedSpace_ae μ S hS _).2
  filter_upwards [cutoff_ae μ S hS u] with x hx hs
  rw [hx, indicator_of_notMem hs]

/-- Actual projection from full spatial L² to its supported Hilbert subspace. -/
def projection : Lp V 2 μ →L[ℝ] supportedSpace (V := V) μ S hS :=
  (cutoffOperator μ S hS).codRestrict (supportedSpace μ S hS) (cutoff_mem μ S hS)

/-- The projection has norm at most one. -/
theorem projection_norm : ‖projection (V := V) μ S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  change ‖cutoff μ S hS u‖ ≤ (1 : ℝ)*‖u‖
  simpa only [one_mul] using cutoff_norm μ S hS u

/-- Inclusion after projection fixes every already supported field. -/
theorem projection_supported (u : supportedSpace (V := V) μ S hS) :
    projection μ S hS (u : Lp V 2 μ) = u := by
  apply Subtype.ext
  exact ((mem_supportedSpace_iff μ S hS (u : Lp V 2 μ)).1 u.property).symm

end EulerLpSupportedSubspace
