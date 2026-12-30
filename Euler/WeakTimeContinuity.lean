module
public import Euler.ClassicalBridge
import Lean.Elab.Tactic.RCases
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Archimedean
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.QuadraticAlgebra.Defs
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
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.MulOpposite
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.SemiNormedGrp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Triangulated.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.FinEnum
import Mathlib.Data.Holor
import Mathlib.Data.Matrix.DMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Sigma.Order
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.GroupTheory.IsPerfect
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.BilinearForm.Isometry
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Booleanisation
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Grade
import Mathlib.Order.Interval.Lex
import Mathlib.Order.Quotient
import Mathlib.Order.Shrink
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Kernel.Defs
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.Rep.Basic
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
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.Topology.Algebra.Constructions.DomMulAct
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Filter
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
import Mathlib.Topology.Separation.AlexandrovDiscrete
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Specialization
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.WithTopology
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Weak time continuity in `L²`

A Comparator solution is jointly smooth on the closed nonnegative time
half-space. Consequently its pairings with continuous compactly supported
test fields vary continuously, including at time zero. The uniform energy
bound and density of compactly supported continuous functions extend this
to all `L²` test fields. No spatial derivative integrability or energy
conservation assumption is used here.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem inner_toLp_eq_integral
    (a b : ℝ³ → ℝ³) (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, inner ℝ (a x) (b x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hax hbx
  rw [hax, hbx]

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- Pairing the velocity with a continuous compactly supported test field is
continuous on the entire nonnegative time interval. -/
theorem velocity_test_pairing_continuousOn
    (φ : ℝ³ → ℝ³) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ => ∫ x : ℝ³, inner ℝ (φ x) (v x t)) (Ici 0) := by
  apply continuousOn_integral_of_compact_support hφc
  · apply (hφ.comp continuous_snd).continuousOn.inner
    exact h.velocity_smooth.continuousOn.comp continuous_swap.continuousOn
      (fun z hz => ⟨mem_univ _, hz.1⟩)
  · intro t x _ hx
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- The natural velocity path in the Hilbert space `L²`. -/
def velocityLp (t : Ici (0 : ℝ)) : Lp ℝ³ 2 (volume : Measure ℝ³) :=
  (h.velocity_memLp t t.property).toLp (v · t)

theorem velocityLp_norm_sq (t : Ici (0 : ℝ)) :
    ‖h.velocityLp t‖ ^ 2 = ∫ x : ℝ³, ‖v x t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold velocityLp
  rw [inner_toLp_eq_integral]
  simp only [real_inner_self_eq_norm_sq]

/-- The Comparator energy condition gives a uniform Hilbert space norm bound. -/
theorem velocityLp_norm_bounded :
    ∃ M : ℝ, 0 < M ∧ ∀ t : Ici (0 : ℝ), ‖h.velocityLp t‖ ≤ M := by
  obtain ⟨E, hE⟩ := h.globally_bounded_energy
  refine ⟨|E| + 1, by positivity, ?_⟩
  intro t
  have he : ‖h.velocityLp t‖ ^ 2 < E := by
    rw [h.velocityLp_norm_sq]
    exact hE t t.property
  have habs := le_abs_self E
  have habs0 := abs_nonneg E
  have hn := norm_nonneg (h.velocityLp t)
  nlinarith [sq_nonneg (|E|)]

/-- Every `L²` test pairing is continuous. This is weak time continuity of the
velocity in `L²`, derived from the exact Comparator hypotheses. -/
theorem velocityLp_weakly_continuous (φ : Lp ℝ³ 2 (volume : Measure ℝ³)) :
    Continuous (fun t : Ici (0 : ℝ) => inner ℝ φ (h.velocityLp t)) := by
  obtain ⟨M, hM, hbound⟩ := h.velocityLp_norm_bounded
  apply Metric.continuous_iff.2
  intro t₀ ε hε
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hgc, hgapprox, hgcont, hg⟩ :=
    (Lp.memLp φ).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ENNReal) ≠ ⊤) (by positivity : ENNReal.ofReal δ ≠ 0)
  have happrox : ‖φ - hg.toLp g‖ ≤ δ := by
    have heq : ‖φ - hg.toLp g‖ =
        (eLpNorm ((φ : ℝ³ → ℝ³) - g) 2 volume).toReal := by
      conv_lhs => rw [← Lp.toLp_coeFn φ (Lp.memLp φ), ← MemLp.toLp_sub]
      exact Lp.norm_toLp _ _
    rw [heq]
    exact (ENNReal.toReal_mono (by simp) hgapprox).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hgpath : Continuous (fun t : Ici (0 : ℝ) =>
      inner ℝ (hg.toLp g) (h.velocityLp t)) := by
    have hc := continuousOn_iff_continuous_domRestrict.mp
      (h.velocity_test_pairing_continuousOn g hgcont hgc)
    change Continuous (fun t : Ici (0 : ℝ) => ∫ x : ℝ³, inner ℝ (g x) (v x t)) at hc
    simpa only [velocityLp, inner_toLp_eq_integral] using hc
  have herr (t : Ici (0 : ℝ)) :
      dist (inner ℝ φ (h.velocityLp t))
        (inner ℝ (hg.toLp g) (h.velocityLp t)) ≤ δ * M := by
    rw [dist_eq_norm, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul happrox (hbound t)
      (norm_nonneg _) hδ.le)
  obtain ⟨η, hη, hηbound⟩ := (Metric.continuousAt_iff.mp hgpath.continuousAt)
    (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht => ?_⟩
  have hmid := hηbound ht
  have hlast := herr t₀
  rw [dist_comm] at hlast
  calc
    dist (inner ℝ φ (h.velocityLp t)) (inner ℝ φ (h.velocityLp t₀))
      ≤ dist (inner ℝ φ (h.velocityLp t)) (inner ℝ (hg.toLp g) (h.velocityLp t)) +
          dist (inner ℝ (hg.toLp g) (h.velocityLp t))
            (inner ℝ (hg.toLp g) (h.velocityLp t₀)) +
          dist (inner ℝ (hg.toLp g) (h.velocityLp t₀)) (inner ℝ φ (h.velocityLp t₀)) :=
        dist_triangle4 _ _ _ _
    _ < δ * M + ε / 2 + δ * M := by linarith [herr t]
    _ = ε := by dsimp [δ]; field_simp; ring

end Euler.EulerExistenceAndSmoothnessR3
