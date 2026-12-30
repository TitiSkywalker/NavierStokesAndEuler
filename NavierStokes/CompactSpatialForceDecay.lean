module
public import NavierStokes.ComparatorBridge
import Lean.Elab.Tactic.RCases
import Mathlib.Algebra.Category.GrpWithZero
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.NNRat.Floor
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.GroupTheory.IsPerfect
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Booleanisation
import Mathlib.Order.Category.PartOrdEmb
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Nucleus
import Mathlib.Order.Shrink
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.Class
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
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.Topology.Algebra.Constructions.DomMulAct
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Category.TopCommRingCat
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Filter
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.List
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Order.Category.FrameAdjunction
import Mathlib.Topology.Order.Completion
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Order.Priestley
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.AlexandrovDiscrete
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sets.Order
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.Hom
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Space-time decay from compact spatial and future time support

Unlike the periodic force bound, these estimates use one compact subset of
Euclidean space. They bound the full one-sided space-time derivative tensors,
including time zero, and allow every real decay exponent.
-/

noncomputable section

namespace NavierStokes.CompactSpatialForceDecay

open Set Filter Function ProblemStatement
open scoped ContDiff Topology

/-- A single spatial support set works at every physical time. -/
def SupportedIn (K : Set Space) (f : VelocityField) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : Space, x ∉ K → f (t, x) = 0

theorem jet_zero_outside {K : Set Space} (hK : IsClosed K) {f : VelocityField}
    (hf : SupportedIn K f) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) {x : Space} (hx : x ∉ K) :
    iteratedFDerivWithin ℝ m f futureDomain (t, x) = 0 := by
  have he : f =ᶠ[𝓝[futureDomain] (t, x)] (fun _ => 0) := by
    have hU : {z : SpaceTime | z.2 ∉ K} ∈ 𝓝 (t, x) :=
      (hK.isOpen_compl.preimage continuous_snd).mem_nhds hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with z hz hd
    exact hf z.1 hd.1 z.2 hz
  simpa using he.iteratedFDerivWithin_eq (hf t ht x hx) m (𝕜 := ℝ)

theorem jet_zero_after {f : VelocityField} {T : ℝ}
    (hf : ∀ t : ℝ, T ≤ t → ∀ x : Space, f (t, x) = 0)
    (m : ℕ) {t : ℝ} (ht : T < t) (x : Space) :
    iteratedFDerivWithin ℝ m f futureDomain (t, x) = 0 := by
  have he : f =ᶠ[𝓝[futureDomain] (t, x)] (fun _ => 0) := by
    have hU : {z : SpaceTime | T < z.1} ∈ 𝓝 (t, x) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU] with z hz
    exact hf z.1 hz.le z.2
  simpa using he.iteratedFDerivWithin_eq (hf t ht.le x) m (𝕜 := ℝ)

/-- Compactness bounds the weighted jet itself, so no restriction on `K` is needed. -/
theorem jet_decay {S : Set Space} (hS : IsCompact S) {f : VelocityField}
    (hf : ContDiffOn ℝ ∞ f futureDomain) (hs : SupportedIn S f)
    (htime : CompactFutureTimeSupport f) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
      ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ ≤ C / (1 + ‖x‖ + t) ^ K := by
  obtain ⟨T, hT, hz⟩ := htime
  let J := iteratedFDerivWithin ℝ m f futureDomain
  have hj : ContinuousOn J futureDomain :=
    hf.continuousOn_iteratedFDerivWithin
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl m).le
      ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
  have hsub : Icc (0 : ℝ) (T + 1) ×ˢ S ⊆ futureDomain :=
    fun _ h => ⟨h.1.1, mem_univ _⟩
  have hw : ContinuousOn (fun z : SpaceTime => (1 + ‖z.2‖ + z.1) ^ K)
      (Icc (0 : ℝ) (T + 1) ×ˢ S) := by
    apply ((continuous_const.add continuous_snd.norm).add continuous_fst).continuousOn.rpow_const
    intro z hz
    left
    change 1 + ‖z.2‖ + z.1 ≠ 0
    have htz : 0 ≤ z.1 := hz.1.1
    exact ne_of_gt (by linarith [norm_nonneg z.2])
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (((hj.mono hsub).norm).mul hw)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht x
  have hp : 0 < (1 + ‖x‖ + t) ^ K := Real.rpow_pos_of_pos (by positivity) K
  by_cases hx : x ∈ S
  · by_cases htt : t ≤ T + 1
    · apply (le_div_iff₀ hp).mpr
      have hb := hM (t, x) ⟨⟨ht, htt⟩, hx⟩
      exact (le_abs_self _).trans (hb.trans (le_max_left _ _))
    · rw [jet_zero_after hz m (by linarith) x, norm_zero]
      exact le_of_lt (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hp)
  · rw [jet_zero_outside hS.isClosed hs m ht hx, norm_zero]
    exact le_of_lt (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hp)

theorem forceConditionDecay {S : Set Space} (hS : IsCompact S) {f : VelocityField}
    (hf : ContDiffOn ℝ ∞ f futureDomain) (hs : SupportedIn S f)
    (htime : CompactFutureTimeSupport f) :
    Comparator.ForceConditionDecay (ComparatorBridge.toComparator f) := by
  refine ⟨⟨ComparatorBridge.toComparator_smooth hf⟩, ?_⟩
  intro m K
  obtain ⟨C, _, hb⟩ := jet_decay hS hf hs htime m K
  refine ⟨C, ?_⟩
  intro x t ht
  rw [ComparatorBridge.toComparator_jet_norm f m x ht]
  exact hb t ht x

end NavierStokes.CompactSpatialForceDecay
