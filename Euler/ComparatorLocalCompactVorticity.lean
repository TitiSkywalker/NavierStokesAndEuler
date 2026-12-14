module
import Batteries.Recycling.RBTree.Basic
import Mathlib.Algebra.AddConstMap.Equiv
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Category.Semigrp.Basic
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.Module.Lattice
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Symmetrized
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.SemiNormedGrp.Kernels
import Mathlib.Analysis.Normed.Lp.Finsupp
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Tiling.Tile
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.Reduce
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.FinEnum
import Mathlib.Data.Finmap
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Holor
import Mathlib.Data.Matrix.DMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Num.ZNum
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Semiquot
import Mathlib.Data.Sigma.Order
import Mathlib.Data.String.Basic
import Mathlib.Data.WSeq.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.MulOpposite
import Mathlib.LinearAlgebra.BilinearForm.Isometry
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.WithConv
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.PartialEquiv
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Booleanisation
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Extension.Well
import Mathlib.Order.Interval.Lex
import Mathlib.Order.Shrink
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Grassmannian
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.NormalClosure
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Lists
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.Class
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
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
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.Topology.Algebra.Constructions.DomMulAct
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.Profinite.Nobeling.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Filter
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.List
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.BundledFun
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Order.Category.FrameAdjunction
import Mathlib.Topology.Order.Completion
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Sets.Order
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Specialization
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.WithTopology
import Std.Data.ExtHashSet.Basic
import Std.Data.ExtTreeSet.Basic
import Std.Data.TreeSet.Raw.Basic
import Std.Http.Data.Headers
import Std.Sat.AIG.Basic
import Std.Sat.CNF.Basic
import Euler.ScalarEulerVorticity
public import Euler.NoIncomingVorticity
public import Euler.ReversedVorticityTransport
public import Euler.TruncationFamily
public import Euler.TruncatedBackwardFlow
public import Euler.LocalFlowTrap
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Short-time compact vorticity from finite-energy truncations

The auxiliary characteristics are global flows of compact solenoidal
truncations. The construction does not require global trajectories of the
untruncated Comparator velocity.
-/

noncomputable section


open Set MeasureTheory EulerSmoothLimit EulerMeanCutoffCurl
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- One compact spacetime cylinder supplies a common local speed bound and
one positive trapping time for every truncation agreeing on that cylinder. -/
theorem exists_local_trapping_constants
    (hc : HasCompactSupport (vectorCurl u₀)) :
    ∃ A M δ : ℝ, 0 < A ∧ 0 < M ∧ 0 < δ ∧ δ ≤ 1 ∧ δ * M < 1 ∧
      (∀ x ∈ tsupport (vectorCurl u₀), ‖x‖ ≤ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ A + 1 → ‖v x t‖ ≤ M) := by
  obtain ⟨A, hA, hAbound⟩ := hc.isBounded.exists_pos_norm_le
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) (A + 1)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hv : ContinuousOn (fun z : ℝ × Space => v z.2 z.1)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) (A + 1)) :=
    h.velocity_joint_contDiffOn.continuousOn.mono (by
      intro z hz
      exact ⟨hz.1.1, mem_univ _⟩)
  obtain ⟨M, hM, hMb⟩ := (hcompact.image_of_continuousOn hv).isBounded.exists_pos_norm_le
  let δ : ℝ := min 1 (1 / (2 * M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδM : δ * M < 1 := by
    have hm : δ * M ≤ (1 / (2 * M)) * M :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
    have he : (1 / (2 * M)) * M = 1 / 2 := by field_simp
    rw [he] at hm
    linarith
  refine ⟨A, M, δ, hA, hM, hδ, min_le_left _ _, hδM, hAbound, ?_⟩
  intro t ht x hx
  apply hMb (v x t)
  refine ⟨(t, x), ⟨ht, ?_⟩, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx


omit h in
private theorem truncation_realField_agrees
    (F : ComparatorBridge.FiniteEnergyTruncationFamily v)
    (R : ℝ) (hR : 0 < R) (r : ℝ) (hr : r ∈ Icc 0 1)
    (x : Space) (hx : ‖x‖ < R) :
    (F.coefficient R).realField 1 zero_le_one r x = v x r := by
  change (F.coefficient R).field (projIcc 0 1 zero_le_one r) x = _
  rw [F.agrees R hR _ x hx]
  simp only [projIcc_of_mem zero_le_one hr]

/-- The approximation radius is enlarged to include the one fixed trapping
ball. This gives valid approximants even for nonpositive requested radii. -/
def locallyTrappedBackwardFlows
    (F : ComparatorBridge.FiniteEnergyTruncationFamily v)
    (A M δ T : ℝ) (hA : 0 < A) (hM : 0 < M)
    (hδ1 : δ ≤ 1) (hδM : δ * M < 1) (hT : T ∈ Icc 0 δ)
    (hAbound : ∀ x ∈ tsupport (vectorCurl u₀), ‖x‖ ≤ A)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ A + 1 → ‖v x t‖ ≤ M) :
    ComparatorBridge.BackwardVorticityFlows T F.energy (A + 1)
      (tsupport (vectorCurl u₀)) (vectorCurl u₀) (vectorCurl (v · T)) := by
  let ρ : ℝ → ℝ := fun R => max R (A + 2)
  have hρ (R : ℝ) : 0 < ρ R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hT1 : T ≤ 1 := hT.2.trans hδ1
  let C (R : ℝ) := F.coefficient (ρ R)
  let X (R s : ℝ) := ComparatorBridge.TruncatedBackwardFlow.homeomorph (C R) T hT.1 hT1 s
  let V (R : ℝ) := ComparatorBridge.TruncatedBackwardFlow.velocity (C R) T hT.1 hT1
  refine {
    flow := X
    velocity := V
    time_nonneg := hT.1
    preserves_volume := ?_
    initial_map := ?_
    joint_measurable := ?_
    velocity_memLp := ?_
    energy_bound := ?_
    curve_continuous := ?_
    speed_continuous := ?_
    curve_derivative := ?_
    initial_support := subset_tsupport _
    transport_nonzero := ?_
    forward_trap := ?_ }
  · intro R s
    exact ComparatorBridge.TruncatedBackwardFlow.homeomorph_measurePreserving
      (C R) T hT.1 hT1 volume (F.divergence (ρ R) (hρ R)) s
  · intro R x
    exact ComparatorBridge.TruncatedBackwardFlow.homeomorph_zero (C R) T hT.1 hT1 x
  · intro R
    exact ComparatorBridge.TruncatedBackwardFlow.action_joint_measurable (C R) T hT.1 hT1 volume
  · intro R s
    exact ComparatorBridge.TruncatedBackwardFlow.velocity_memLp
      (C R) T hT.1 hT1 volume (F.memLp (ρ R) (hρ R)) s
  · intro R s
    exact ComparatorBridge.TruncatedBackwardFlow.velocity_energy
      (C R) T hT.1 hT1 volume F.energy (F.energy_bound (ρ R) (hρ R)) s
  · intro R x
    exact (ComparatorBridge.TruncatedBackwardFlow.curve_continuous (C R) T hT.1 hT1 x).continuousOn
  · intro R x
    exact (ComparatorBridge.TruncatedBackwardFlow.speed_continuous (C R) T hT.1 hT1 x).continuousOn
  · intro R x s hs
    exact ComparatorBridge.TruncatedBackwardFlow.curve_hasDerivAt (C R) T hT.1 hT1 x s hs
  · intro R x hstay hnz
    have he : (v · 0) = u₀ := funext h.initial_condition
    rw [← he]
    apply h.vorticity_ne_zero_along_reverse_trajectory
      (fun s => X R s x) T hT.1
      (ComparatorBridge.TruncatedBackwardFlow.curve_continuous (C R) T hT.1 hT1 x).continuousOn
    · intro s hs
      have hd := ComparatorBridge.TruncatedBackwardFlow.curve_hasDerivAt
        (C R) T hT.1 hT1 x s hs
      have hv : V R s (X R s x) = -v (X R s x) (T - s) := by
        change ComparatorBridge.TruncatedBackwardFlow.velocity (C R) T hT.1 hT1 s (X R s x) = _
        rw [ComparatorBridge.TruncatedBackwardFlow.velocity_eq_realField
          (C R) T hT.1 hT1 s ⟨hs.1.le, hs.2.le⟩]
        rw [truncation_realField_agrees F (ρ R) (hρ R) (T - s)
          ⟨sub_nonneg.mpr hs.2.le, by linarith [hs.1]⟩ (X R s x)
          ((hstay s ⟨hs.1.le, hs.2.le⟩).trans_le (le_max_left _ _))]
      exact hv ▸ hd
    · simpa only [X, ComparatorBridge.TruncatedBackwardFlow.homeomorph_zero] using hnz
  · intro R a ha
    let Z := ComparatorBridge.TruncatedBackwardFlow.endpointPath (C R) T hT.1 hT1 a
    have hsmall : T * M < (A + 1) - A := by
      have hm := mul_le_mul_of_nonneg_right hT.2 hM.le
      linarith
    have hz := EulerComparatorLocalFlow.norm_lt_of_local_speed_bound
      Z ((C R).realField 1 zero_le_one) hM.le (by linarith : A < A + 1) hsmall
      (ComparatorBridge.TruncatedBackwardFlow.endpointPath_continuous (C R) T hT.1 hT1 a).continuousOn
      (ComparatorBridge.TruncatedBackwardFlow.endpointPath_hasDerivAt (C R) T hT.1 hT1 a)
      (by simpa only [Z, ComparatorBridge.TruncatedBackwardFlow.endpointPath_zero] using hAbound a ha)
      (by
        intro r hr x hx
        rw [truncation_realField_agrees F (ρ R) (hρ R) r ⟨hr.1, hr.2.trans hT1⟩ x
          (lt_of_le_of_lt hx (lt_of_lt_of_le (by linarith) (le_max_right _ _)))]
        exact hspeed r ⟨hr.1, hr.2.trans hT1⟩ x hx)
      T ⟨hT.1, le_rfl⟩
    simpa only [Z, X, ComparatorBridge.TruncatedBackwardFlow.endpointPath_end] using hz.le

/-- Finite-energy solenoidal truncations imply compact vorticity for a
uniform positive interval, using only the Comparator solution assumptions. -/
theorem local_compact_vorticity_of_truncationFamily
    (F : ComparatorBridge.FiniteEnergyTruncationFamily v)
    (hc : HasCompactSupport (vectorCurl u₀)) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ,
      tsupport (vectorCurl (v · t)) ⊆ Metric.closedBall (0 : Space) B := by
  obtain ⟨A, M, δ, hA, hM, hδ, hδ1, hδM, hAbound, hspeed⟩ :=
    h.exists_local_trapping_constants hc
  refine ⟨δ, A + 1, hδ, ?_⟩
  intro t ht
  let G := h.locallyTrappedBackwardFlows F A M δ t hA hM hδ1 hδM ht hAbound hspeed
  exact closure_minimal (G.support_subset_closedBall
    (EulerMeanVectorIdentities.vectorCurl_smooth (v · t) (h.velocity_contDiff t ht.1)).continuous)
    Metric.isClosed_closedBall


end Euler.EulerExistenceAndSmoothnessR3
