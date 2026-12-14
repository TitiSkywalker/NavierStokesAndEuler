module
public import Euler.ClassicalBridge
import Batteries.Recycling.RBTree.Basic
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Presentation.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Symmetrized
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Algebra.WithConv
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Group.SemiNormedGrp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Tiling.Tile
import Mathlib.Computability.Language
import Mathlib.Computability.PartrecCode
import Mathlib.Data.FinEnum
import Mathlib.Data.Finmap
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Holor
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Num.ZNum
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Semiquot
import Mathlib.Data.Sigma.Order
import Mathlib.Data.WSeq.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.RootSystem.RootPairingCat
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Booleanisation
import Mathlib.Order.Category.PartOrdEmb
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Interval.Lex
import Mathlib.Order.Nucleus
import Mathlib.Order.Quotient
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.SetTheory.Lists
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.Class
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.ContinuousAffineMap.Topology
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Order.Module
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
import Euler.CurlTimeDerivative
public import Euler.CurlTransportAlgebra
import Euler.VorticityTransport
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The ordinary vorticity equation of a Comparator solution follows from
its scalar-pressure, unforced Euler equation. -/

noncomputable section

open Set InnerProductSpace EulerSmoothLimit EulerMeanCutoffCurl
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The reference's joint smoothness in time-first coordinates. -/
theorem velocity_joint_contDiffAt (t : ℝ) (ht : 0 < t) (x : Space) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => v z.2 z.1) (t, x) := by
  have hc : ContDiffAt ℝ ∞ (Function.uncurry v) (x, t) :=
    h.velocity_smooth.contDiffAt (prod_mem_nhds Filter.univ_mem (Ici_mem_nhds ht))
  exact hc.comp (t, x) (contDiffAt_snd.prodMk contDiffAt_fst)

/-- The actual time derivative of vorticity, obtained by taking curl of the
scalar-pressure Euler equation and commuting the ordinary derivatives. -/
theorem vorticity_hasDerivAt (t : ℝ) (ht : 0 < t) (x : Space) :
    HasDerivAt (fun r => vectorCurl (v · r) x)
      (fderiv ℝ (v · t) x (vectorCurl (v · t) x) -
        fderiv ℝ (vectorCurl (v · t)) x (v x t)) t := by
  have hc := ComparatorBridge.vectorCurl_hasDerivAt
    ((h.velocity_joint_contDiffAt t ht x).of_le (by simp))
  have heq : (fun y => deriv (v y ·) t) =
      (fun y => -fderiv ℝ (v · t) y (v y t) - gradient (p · t) y) := by
    funext y
    exact (h.pointwise_euler y t ht).deriv
  have hdiv : EulerSmoothLimit.divergence (v · t) x = 0 := h.div_free x t ht.le
  rw [heq, EulerComparatorCurlTransport.vectorCurl_euler_rhs (v · t) (p · t)
    (h.velocity_contDiff t ht.le) (h.pressure_contDiff t ht.le) x hdiv] at hc
  exact hc

/-- The full spacetime derivative of ordinary curl satisfies the vorticity
stretching law in the material direction `(1,v)`. -/
theorem vorticity_material_derivative (t : ℝ) (ht : 0 < t) (x : Space) :
    fderiv ℝ (fun z : ℝ × Space => vectorCurl (v · z.1) z.2)
      (t, x) (1, v x t) = fderiv ℝ (v · t) x (vectorCurl (v · t) x) := by
  rw [ComparatorBridge.joint_vectorCurl_fderiv_apply
    (h.velocity_joint_contDiffAt t ht x)]
  have hcurl : vectorCurl (fun y => deriv (v y ·) t) x =
      fderiv ℝ (v · t) x (vectorCurl (v · t) x) -
        fderiv ℝ (vectorCurl (v · t)) x (v x t) := by
    exact (ComparatorBridge.vectorCurl_hasDerivAt
      ((h.velocity_joint_contDiffAt t ht x).of_le (by simp))).unique
      (h.vorticity_hasDerivAt t ht x)
  rw [hcurl]
  abel


/-- Joint smoothness in time-first coordinates, including the initial time. -/
theorem velocity_joint_contDiffOn :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => v z.2 z.1)
      (Ici 0 ×ˢ (univ : Set Space)) :=
  h.velocity_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun _z hz => ⟨mem_univ _, hz.1⟩)

/-- Ordinary spatial derivatives remain jointly continuous at time zero. -/
theorem velocity_spatial_fderiv_continuousOn :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (v · z.1) z.2)
      (Ici 0 ×ˢ (univ : Set Space)) :=
  (ComparatorBridge.joint_spatial_fderiv_contDiffOn h.velocity_joint_contDiffOn).continuousOn

/-- Vorticity is jointly continuous through the initial time. -/
theorem vorticity_continuousOn :
    ContinuousOn (fun z : ℝ × Space => vectorCurl (v · z.1) z.2)
      (Ici 0 ×ˢ (univ : Set Space)) :=
  (ComparatorBridge.joint_vectorCurl_contDiffOn h.velocity_joint_contDiffOn).continuousOn

/-- Zero vorticity is preserved on any genuine particle trajectory that
exists on the whole compact time interval. -/
theorem vorticity_eq_zero_along_trajectory
    (X : ℝ → Space) (T : ℝ) (hX : ContinuousOn X (Icc 0 T))
    (hXd : ∀ r ∈ Ioo 0 T, HasDerivAt X (v (X r) r) r)
    (hz : vectorCurl (v · 0) (X 0) = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    vectorCurl (v · t) (X t) = 0 := by
  apply ComparatorBridge.transport_eq_zero_along_trajectory
    (fun z : ℝ × Space => vectorCurl (v · z.1) z.2)
    (fun z : ℝ × Space => v z.2 z.1) X T
  · exact h.vorticity_continuousOn.mono
      (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
  · exact hX
  · exact h.velocity_spatial_fderiv_continuousOn.comp (continuousOn_id.prodMk hX)
      (fun r hr => ⟨hr.1, mem_univ _⟩)
  · intro r hr
    exact (ComparatorBridge.joint_vectorCurl_contDiffAt
      (h.velocity_joint_contDiffAt r hr.1 (X r))).differentiableAt (by simp)
  · intro r hr
    exact h.vorticity_material_derivative r hr.1 (X r)
  · exact hXd
  · exact hz
  · exact ht

end Euler.EulerExistenceAndSmoothnessR3
