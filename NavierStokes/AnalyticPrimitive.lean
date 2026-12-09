module

public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SProd
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Bases.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.Defs
public import Mathlib.Util.Notation3
open Complex

@[expose] public section

/-!
# An actual holomorphic primitive on a convex open set

The primitive is the radial segment integral. Its derivative is proved by
differentiating under a uniformly dominated integral on a compact local product,
then applying the real fundamental theorem of calculus along the segment.
No disk containing the entire domain and no assumed primitive are required.
-/

noncomputable section

namespace NavierStokes.AnalyticPrimitive

open Set Filter MeasureTheory Metric
open scoped Topology Interval ContDiff

/-- Integration along the straight segment from zero to `z`. -/
def primitive (g : ℂ → ℂ) (z : ℂ) : ℂ := z * ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)

@[simp] theorem primitive_zero g : primitive g 0 = 0 := by
  simp [primitive]

theorem primitive_eq_integral g z :
    primitive g z = ∫ t in (0 : ℝ)..1, z * g ((t : ℂ) * z) := by aesop

theorem segment_mem {U} (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U)
    {z} (hz : z ∈ U) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ U := by
  simpa [real_smul] using hU.smul_mem_of_zero_mem h0 hz ht

theorem continuousOn_segment {U} (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U)
    {g : ℂ → ℂ} (hg : ContinuousOn g U) {z} (hz : z ∈ U) :
    ContinuousOn (fun t : ℝ => g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) := hg.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
    (fun _ ht => segment_mem hU h0 hz ht)

/-- The complex derivative of the parameter-dependent integrand. -/
def integrandDerivative (g : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  g ((t : ℂ) * z) + ((t : ℂ) * z) * deriv g ((t : ℂ) * z)

theorem integrand_hasDerivAt {U} (ho : IsOpen U) {g}
    (hg : DifferentiableOn ℂ g U) {z} {t : ℝ} (htz : (t : ℂ) * z ∈ U) :
    HasDerivAt (fun w => w * g ((t : ℂ) * w)) (integrandDerivative g z t) z := by
  have hgd := (hg _ htz).differentiableAt (ho.mem_nhds htz)
  convert! (hasDerivAt_id z).mul (hgd.hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul (t : ℂ))) using 1
  simp [integrandDerivative, Function.comp_apply, id_eq, mul_one, one_mul]
  ring

theorem integrandDerivative_continuousOn_segment {U} (ho : IsOpen U)
    (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {g}
    (hg : DifferentiableOn ℂ g U) {z} (hz : z ∈ U) :
    ContinuousOn (integrandDerivative g z) (Icc (0 : ℝ) 1) := (continuousOn_segment hU h0 hg.continuousOn hz).add
    ((Complex.continuous_ofReal.mul continuous_const).continuousOn.mul
      (continuousOn_segment hU h0 (hg.deriv ho).continuousOn hz))

theorem integral_integrandDerivative {U} (ho : IsOpen U)
    (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {g}
    (hg : DifferentiableOn ℂ g U) {z} (hz : z ∈ U) :
    (∫ t in (0 : ℝ)..1, integrandDerivative g z t) = g z := by
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => (s : ℂ) * g ((s : ℂ) * z))
      (f' := integrandDerivative g z) (a := 0) (b := 1)
      (fun t ht => (fun {U : Set ℂ} ho {g : ℂ → ℂ}
        (hg : DifferentiableOn ℂ g U) {z : ℂ} {t : ℝ} (htz : (t : ℂ) * z ∈ U) ↦ show HasDerivAt (fun s : ℝ => (s : ℂ) * g ((s : ℂ) * z))
          (integrandDerivative g z t) t by
          have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := ofRealCLM.hasDerivAt (x := t)
          convert! ht.mul (((hg _ htz).differentiableAt (ho.mem_nhds htz)).hasDerivAt.comp t (ht.mul_const z)) using 1
          simp [integrandDerivative, Function.comp_apply]
          ring) ho hg
        (segment_mem hU h0 hz (by simpa [uIcc_of_le zero_le_one] using ht))) ((integrandDerivative_continuousOn_segment ho hU h0 hg hz).intervalIntegrable_of_Icc
            (by norm_num : (0 : ℝ) ≤ 1) : IntervalIntegrable (integrandDerivative g z) volume 0 1))

/-- An actual holomorphic primitive on any convex open neighborhood of zero. -/
theorem hasDerivAt_primitive {U} (ho : IsOpen U)
    (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {g}
    (hg : DifferentiableOn ℂ g U) {z} (hz : z ∈ U) :
    HasDerivAt (primitive g) (g z) z := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hz)
  let K : Set (ℂ × ℝ) := closedBall z r ×ˢ Icc (0 : ℝ) 1
  have hm : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
    (continuous_ofReal.comp continuous_snd).mul continuous_fst
  have hmU : MapsTo (fun p => (p.2 : ℂ) * p.1) K U := by
    intro p hp
    exact segment_mem hU h0 (hrU hp.1) hp.2
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z r).prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn (show ContinuousOn (fun p => integrandDerivative g p.1 p.2) K by
      exact (hg.continuousOn.comp hm.continuousOn hmU).add
        (hm.continuousOn.mul ((hg.deriv ho).continuousOn.comp hm.continuousOn hmU)))
  have hA : ∀ w ∈ U, IntervalIntegrable (fun t => w * g ((t : ℂ) * w))
      volume 0 1 := by
    intro w hw
    exact (continuousOn_const.mul
      (continuousOn_segment hU h0 hg.continuousOn hw)).intervalIntegrable_of_Icc (by norm_num)
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => w * g ((t : ℂ) * w)) (F' := integrandDerivative g)
    (bound := fun _ => C) (ball_mem_nhds _ hr) (show ∀ᶠ w in 𝓝 z, AEStronglyMeasurable
      (fun t : ℝ => w * g ((t : ℂ) * w)) (volume.restrict (Ι (0 : ℝ) 1)) by
        filter_upwards [ball_mem_nhds z hr] with w hw
        simpa only [uIoc_of_le zero_le_one] using
          (hA w (hrU (ball_subset_closedBall hw))).aestronglyMeasurable) (hA z hz) (show AEStronglyMeasurable (integrandDerivative g z)
      (volume.restrict (Ι (0 : ℝ) 1)) by
              simpa only [uIoc_of_le zero_le_one] using ((integrandDerivative_continuousOn_segment ho hU h0 hg hz).intervalIntegrable_of_Icc
                  (by norm_num : (0 : ℝ) ≤ 1) : IntervalIntegrable (integrandDerivative g z) volume 0 1).aestronglyMeasurable) (show ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ ball z r,
      ‖integrandDerivative g w t‖ ≤ C by
        filter_upwards [] with t
        intro ht w hw
        apply hC (w, t)
        exact ⟨ball_subset_closedBall hw,
          by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (show ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ∀ w ∈ ball z r,
      HasDerivAt (fun v => v * g ((t : ℂ) * v)) (integrandDerivative g w t) w by
        filter_upwards [] with t
        intro ht w hw
        exact integrand_hasDerivAt ho hg (segment_mem hU h0
          (hrU (ball_subset_closedBall hw))
          (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht)))).2
  rw [integral_integrandDerivative ho hU h0 hg hz] at hd
  simpa only [← primitive_eq_integral] using hd

theorem differentiableOn_primitive {U} (ho : IsOpen U)
    (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {g}
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (primitive g) U := by
  intro z hz
  exact (hasDerivAt_primitive ho hU h0 hg hz).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_primitive {U} (ho : IsOpen U)
    (hU : Convex ℝ U) (h0 : (0 : ℂ) ∈ U) {g}
    (hg : DifferentiableOn ℂ g U) : AnalyticOnNhd ℂ (primitive g) U :=
  (differentiableOn_primitive ho hU h0 hg).analyticOnNhd ho

/-- If the integrand extends a real function, its segment primitive extends
the corresponding real segment integral exactly. -/
theorem primitive_ofReal g (f : ℝ → ℝ)
    (hreal : ∀ x : ℝ, g x = (f x : ℂ)) (x : ℝ) :
    primitive g x = ((x * ∫ t in (0 : ℝ)..1, f (t * x) : ℝ) : ℂ) := by grind [primitive, intervalIntegral.integral_ofReal, ofReal_mul, ← ofReal_mul]

/-- The normalized exponential built from the actual segment primitive. -/
def amplitude (g : ℂ → ℂ) (Λ C : ℂ) (z : ℂ) : ℂ :=
  exp (Λ * primitive g z) / C

@[simp] theorem amplitude_zero g Λ C : amplitude g Λ C 0 = 1 / C := by
  simp [amplitude]

end NavierStokes.AnalyticPrimitive

end
