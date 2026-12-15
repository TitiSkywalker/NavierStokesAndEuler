module
import Euler.CompactSpatialJets
public import Euler.DivCurlRecovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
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
public import Euler.ScalarEulerVorticity
import Batteries.Recycling.RBTree.Basic
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Archimedean
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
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
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Group.SemiNormedGrp
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Triangulated.Basic
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Tiling.Tile
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.FinEnum
import Mathlib.Data.Finmap
import Mathlib.Data.Holor
import Mathlib.Data.Matrix.DMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Semiquot
import Mathlib.Data.Sigma.Order
import Mathlib.Data.WSeq.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.BilinearForm.Isometry
import Mathlib.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Booleanisation
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Interval.Lex
import Mathlib.Order.Nucleus
import Mathlib.Order.Quotient
import Mathlib.Order.Shrink
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Lists
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.Class
import Mathlib.Topology.Algebra.Constructions.DomMulAct
import Mathlib.Topology.Algebra.ContinuousAffineMap.Topology
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Filter
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Instances.TrivSqZeroExt
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.List
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyFinsupp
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
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Uniform spatial derivative energies for a Comparator solution whose
vorticity stays in one compact set on a finite time interval. Ordinary joint
smoothness supplies the compact source bounds, and elliptic recovery supplies
the velocity derivative bounds. -/

noncomputable section


open Set MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
  EulerMeanHarmonic EulerMeanVectorIdentities EulerMeanCutoffCurl EulerComparatorRecovery
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The literal Laplacian of the velocity is the negative curl of its
vorticity, by solenoidality and the ordinary curl-curl identity. -/
theorem velocity_laplacian_eq_neg_curl_curl (t : ℝ) (ht : 0 ≤ t) :
    Δ (v · t) = -vectorCurl (vectorCurl (v · t)) := by
  have hi := vectorCurl_vectorCurl (v · t) (h.velocity_contDiff t ht)
  have hg : gradient (EulerSmoothLimit.divergence (v · t)) = 0 := by
    rw [show EulerSmoothLimit.divergence (v · t) = (fun _ : Space => (0 : ℝ)) from
      funext (fun x => h.div_free x t ht)]
    funext x
    exact gradient_fun_const x 0
  rw [hg, zero_sub] at hi
  rw [hi, neg_neg]

/-- Locality of curl places the Laplacian support inside the vorticity support. -/
theorem velocity_laplacian_tsupport_subset (t : ℝ) (ht : 0 ≤ t) :
    tsupport (Δ (v · t)) ⊆ tsupport (vectorCurl (v · t)) := by
  rw [h.velocity_laplacian_eq_neg_curl_curl t ht, tsupport_neg]
  exact vectorCurl_support _

/-- Every scalar component of the actual velocity Laplacian remains jointly
smooth through time zero. -/
theorem velocity_laplacian_component_joint_contDiffOn (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => Δ (v · z.1) z.2 j)
      (Ici 0 ×ˢ (univ : Set Space)) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Space => v z.2 z.1 j)
      (Ici 0 ×ˢ (univ : Set Space)) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn h.velocity_joint_contDiffOn
  apply (joint_scalar_laplacian_contDiffOn hs).congr
  intro z hz
  exact vector_laplacian_coordinate (v · z.1) (h.velocity_contDiff z.1 hz.1) z.2 j

/-- Common compact support of vorticity and Comparator joint smoothness
uniformly control every scalar coordinate derivative of the Laplacian. -/
theorem laplacian_component_word_energy_uniform_of_commonCompactCurl
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    (j : Fin 3) (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, wordDerivative word (fun y => Δ (v · t) y j) x ^ 2) ≤ B := by
  apply wordDerivative_energy_uniform_of_compact_support
    (fun z : ℝ × Space => Δ (v · z.1) z.2 j) T K hK
  · exact (h.velocity_laplacian_component_joint_contDiffOn j).mono
      (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
  · intro t ht
    exact (tsupport_comp_subset (g := fun q : Space => q j) rfl (Δ (v · t))).trans
      ((h.velocity_laplacian_tsupport_subset t ht.1).trans (hsupport t ht))

/-- A Comparator solution with common compact vorticity support has uniform
energies for all genuine scalar coordinate derivatives of its velocity. -/
theorem component_word_energy_uniform_of_commonCompactCurl
    (T : ℝ) (K : Set Space) (hK : IsCompact K)
    (hsupport : ∀ t ∈ Icc (0 : ℝ) T, tsupport (vectorCurl (v · t)) ⊆ K)
    (j : Fin 3) (word : List (Fin 3)) :
    ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, wordDerivative word (fun y => v y t j) x ^ 2) ≤ B := by
  let u (t : Icc (0 : ℝ) T) : Space → Space := fun x => v x (t : ℝ)
  have hsource (a : Fin 3) (w : List (Fin 3)) : ∃ B : ℝ,
      ∀ t : Icc (0 : ℝ) T,
        (∫ x, wordDerivative w (fun y => Δ (u t) y a) x ^ 2) ≤ B := by
    obtain ⟨B, hB⟩ := h.laplacian_component_word_energy_uniform_of_commonCompactCurl
      T K hK hsupport a w
    exact ⟨B, fun t => hB t t.property⟩
  have henergy : ∃ B : ℝ, ∀ t : Icc (0 : ℝ) T, (∫ x, ‖u t x‖ ^ 2) ≤ B := by
    obtain ⟨B, hB⟩ := h.globally_bounded_energy
    exact ⟨B, fun t => (hB t t.property.1).le⟩
  obtain ⟨B, hB⟩ := component_wordDerivative_energy_uniform u
    (fun t => h.velocity_contDiff t t.property.1)
    (fun t => h.velocity_memLp t t.property.1)
    (fun t x => h.div_free x t t.property.1)
    (fun t => hK.of_isClosed_subset (isClosed_tsupport _) (hsupport t t.property))
    henergy hsource j word
  exact ⟨B, fun t ht => hB ⟨t, ht⟩⟩

end Euler.EulerExistenceAndSmoothnessR3
