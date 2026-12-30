module
public import NavierStokes.ComparatorDefinitions
import Lean.Elab.Tactic.RCases
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Archimedean.Class
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Symmetrized
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.SemiNormedGrp
import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Triangulated.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.Schreier
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.Tiling.Tile
import Mathlib.Data.FinEnum
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Holor
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Sigma.Order
import Mathlib.FieldTheory.IntermediateField.ExtendRight
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.GroupTheory.IsPerfect
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Order.Booleanisation
import Mathlib.Order.Category.PartOrdEmb
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.Interval.Lex
import Mathlib.Order.Nucleus
import Mathlib.Order.Quotient
import Mathlib.Order.Shrink
import Mathlib.Order.Types.Arithmetic
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.ZFC.Class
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
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Sets.Order
import Mathlib.Topology.Specialization
import Mathlib.Topology.WithTopology
import Std.Tactic.BVDecide.Normalize.Prop
import Std.Time.DateTime.Timestamp
public import NavierStokes.ProblemStatement
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Coordinate and viscosity bridge to the periodic Clay statement

This module translates the project's physical differential operators to the
comparator's operators, and normalizes any positive viscosity to one. It uses
only the independent comparator definitions; no reference theorem is imported.
The application to the constructed candidate is in `ComparatorTheorem`.
-/

noncomputable section

namespace NavierStokes.ComparatorBridge

open Set Function InnerProductSpace ProblemStatement
open scoped ContDiff Laplacian RealInnerProductSpace

/-- Change the argument order from `(time, space)` to `space, time`. -/
def toComparator {V : Type*} (f : SpaceTime → V) : Space → ℝ → V :=
  fun x t => f (t, x)

/-- Change the argument order from `space, time` to `(time, space)`. -/
def fromComparator {V : Type*} (f : Space → ℝ → V) : SpaceTime → V :=
  fun z => f z.2 z.1

theorem divergence_eq (v : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence v t x = Comparator.divergence (fun y => v (t, y)) x := by
  rw [Comparator.divergence, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [spatialDivergence, spatialDerivative, coordinateVector,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem gradient_eq (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient p t x = gradient (fun y => p (t, y)) x := by
  apply ext_inner_left_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  intro i
  simp [pressureGradient, coordinateVector, EuclideanSpace.basisFun_apply,
    inner_gradient_right, EuclideanSpace.inner_single_left, Pi.single_apply]

theorem laplacian_eq (v : VelocityField) (t : ℝ) (x : Space)
    (hv : ContDiff ℝ 2 (fun y => v (t, y))) :
    spatialLaplacian v t x = Δ (fun y => v (t, y)) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [spatialLaplacian, spatialDerivative, EuclideanSpace.basisFun_apply,
    coordinateVector]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => v (t, y))) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem temporalDerivative_eq (v : VelocityField) {t : ℝ} (ht : 0 < t) (x : Space) :
    temporalDerivative v t x = derivWithin (fun s => v (s, x)) (Ici 0) t := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  rfl

/-- Time change and amplitude change for a spacetime field. -/
def rescale {V : Type*} [SMul ℝ V] (a c : ℝ) (f : SpaceTime → V) : SpaceTime → V :=
  fun z => a • f (c * z.1, z.2)

theorem fromComparator_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space → ℝ → V} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ici 0)) :
    ContDiffOn ℝ ∞ (fromComparator f) futureDomain := by
  exact hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun z hz => ⟨mem_univ _, hz.1⟩)

theorem toComparator_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : SpaceTime → V} (hf : ContDiffOn ℝ ∞ f futureDomain) :
    ContDiffOn ℝ ∞ (↿(toComparator f)) (univ ×ˢ Ici 0) := by
  exact hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun z hz => ⟨hz.2, mem_univ _⟩)

theorem toComparator_jet_norm (f : VelocityField) (m : ℕ) (x : Space)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖iteratedFDerivWithin ℝ m (↿(toComparator f)) (univ ×ˢ Ici 0) (x, t)‖ =
      ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ := by
  change ‖iteratedFDerivWithin ℝ m (fun z : Space × ℝ => f (z.2, z.1))
    (univ ×ˢ Ici 0) (x, t)‖ = _
  have hs : UniqueDiffOn ℝ futureDomain :=
    (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have he : (LinearIsometryEquiv.prodComm ℝ Space ℝ) ⁻¹' futureDomain = univ ×ˢ Ici 0 := by
    ext z
    simp [futureDomain, and_comm]
  simpa [he, Function.comp_def, Prod.swap] using
    (LinearIsometryEquiv.prodComm ℝ Space ℝ).norm_iteratedFDerivWithin_comp_right f hs
      (x := (x, t)) ⟨ht, mem_univ _⟩ m

/-- All real decay exponents follow from the nonnegative-exponent jet bounds. -/
theorem forceConditionPeriodic_of_decay {f : VelocityField}
    (hf : ContDiffOn ℝ ∞ f futureDomain)
    (hp : UnitSpatialPeriodsOn (Ici 0) f)
    (hd : ∀ m : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Space,
        ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ ≤ C * (1 + t) ^ (-K)) :
    Comparator.ForceConditionPeriodic (toComparator f) := by
  refine ⟨⟨toComparator_smooth hf⟩, ?_, ?_⟩
  · intro t ht x i
    exact hp t ht x i
  · intro m K
    obtain ⟨C, hC, hb⟩ := hd m (max K 0) (le_max_right _ _)
    refine ⟨C, ?_⟩
    intro x t ht
    rw [toComparator_jet_norm f m x ht, div_eq_mul_inv,
      ← Real.rpow_neg (by linarith : 0 ≤ 1 + t)]
    exact (hb t ht x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))) hC.le)

theorem zero_initial_condition :
    Comparator.InitialVelocityConditionPeriodic (fun _ : Space => (0 : Space)) := by
  refine ⟨⟨?_, contDiff_const⟩, ?_⟩
  · intro x
    exact Comparator.divergence_const 0 x
  · intro x i
    rfl

theorem rescale_spatialDerivative (a c : ℝ) (v : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (rescale a c v) t x = a • spatialDerivative v (c * t) x := congrFun (fderiv_const_smul_field (𝕜 := ℝ) a) x

theorem rescale_divergence (a c : ℝ) (v : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (rescale a c v) t x = a * spatialDivergence v (c * t) x := by
  simp [spatialDivergence, rescale_spatialDerivative, Finset.mul_sum]

theorem rescale_advection (a c : ℝ) (v : VelocityField) (t : ℝ) (x : Space) :
    advection (rescale a c v) t x = a ^ 2 • advection v (c * t) x := by
  simp [advection, rescale_spatialDerivative, rescale, smul_smul, pow_two]

theorem rescale_gradient (a c : ℝ) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (rescale a c p) t x = a • pressureGradient p (c * t) x := by
  unfold pressureGradient rescale
  simp only [← Pi.smul_def, fderiv_const_smul_field]
  simp [smul_smul, Finset.smul_sum]

theorem rescale_laplacian (a c : ℝ) (v : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (rescale a c v) t x = a • spatialLaplacian v (c * t) x := by
  simp only [spatialLaplacian, rescale_spatialDerivative, smul_apply]
  simp only [← Pi.smul_def, fderiv_const_smul_field]
  simp [Finset.smul_sum]

theorem rescale_temporalDerivative (a c : ℝ) (v : VelocityField) (t : ℝ) (x : Space)
    (hv : DifferentiableAt ℝ (fun s => v (s, x)) (c * t)) :
    temporalDerivative (rescale a c v) t x = (a * c) • temporalDerivative v (c * t) x := by
  have hd := (hv.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul c)).const_smul a
  change deriv (fun s => a • v (c * s, x)) t =
    (a * c) • deriv (fun s => v (s, x)) (c * t)
  simpa only [Function.comp_def, Pi.smul_def, mul_one, smul_smul] using hd.deriv

theorem smooth_space_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : SpaceTime → V} (hv : ContDiffOn ℝ ∞ v futureDomain)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun x => v (t, x)) := by
  rw [← contDiffOn_univ]
  exact hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩)

/-- The original project conventions for a global viscosity-one solution. -/
structure GlobalSolutionOne (f : VelocityField) (v : VelocityField) (p : PressureField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ v futureDomain
  pressure_smooth : ContDiffOn ℝ ∞ p futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ici 0) v
  pressure_periodic : UnitSpatialPeriodsOn (Ici 0) p
  initial_velocity : ∀ x : Space, v (0, x) = 0
  divergence_free : ∀ t : ℝ, 0 ≤ t → ∀ x : Space, spatialDivergence v t x = 0
  navier_stokes : ∀ t : ℝ, 0 < t → ∀ x : Space, navierStokesResidual v p t x = f (t, x)

theorem comparator_equation {ν : ℝ} {u₀ : Space → Space} {f v : Space → ℝ → Space}
    {p : Space → ℝ → ℝ}
    (h : Comparator.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ f v p)
    {t : ℝ} (ht : 0 < t) (x : Space) :
    temporalDerivative (fromComparator v) t x + advection (fromComparator v) t x -
      ν • spatialLaplacian (fromComparator v) t x +
      pressureGradient (fromComparator p) t x = f x t := by
  have hv := smooth_space_slice (fromComparator_smooth h.velocity_smooth) ht.le
  rw [temporalDerivative_eq _ ht, laplacian_eq _ _ _ (hv.of_le (by
    exact (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)), gradient_eq]
  change derivWithin (v x) (Ici 0) t + fderiv ℝ (v · t) x (v x t) -
    ν • Δ (v · t) x + gradient (p · t) x = f x t
  rw [h.navier_stokes x t ht.le]
  abel

end NavierStokes.ComparatorBridge
