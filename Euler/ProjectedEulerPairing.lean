module
import Batteries.Recycling.RBTree.Basic
public import Euler.ClassicalBridge
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Archimedean
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.RingQuot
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
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.MulOpposite
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.SemiNormedGrp.Completion
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Category.Bipointed
import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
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
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.FinEnum
import Mathlib.Data.Finmap
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Holor
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Num.ZNum
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PEquiv
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Semiquot
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Data.Sigma.Order
import Mathlib.Data.WSeq.Basic
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Sheaf.Smooth
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.BilinearForm.Isometry
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.RootSystem.RootPairingCat
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LocalField.Basic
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
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Continuous.TopRep
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.GradedAlgebra.AlgHom
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PolynomialLaw.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.SetTheory.Lists
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.ZFC.Class
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.Order.Module
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Category.UniformSpace
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Filter
import Mathlib.Topology.Hom.Open
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.List
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.BundledFun
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Order.Category.FrameAdjunction
import Mathlib.Topology.Order.Completion
import Mathlib.Topology.Order.Hom.Esakia
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Order.Priestley
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.AlexandrovDiscrete
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sets.Order
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Specialization
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.WithTopology
import Std.Data.ExtHashSet.Basic
import Std.Data.ExtTreeSet.Basic
import Std.Data.TreeSet.Raw.Basic
import Std.Http.Data.Headers
import Std.Sat.AIG.Basic
import Std.Sat.CNF.Basic
import Euler.SolutionDefinitions
import Euler.MeanSolenoidalSpace
public import Euler.CompactPressurePairing
public import Euler.LpSmoothField
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The Euler equation tested against compact vector fields

Differentiation under the compact spatial integral uses joint smoothness on
positive times. It does not assume an `L²` time derivative or any pressure
decay.
-/

noncomputable section

open Set Filter MeasureTheory EulerSmoothLimit
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The pointwise Euler equation differentiates every compactly supported
continuous vector test pairing. Pressure is retained in this first identity. -/
theorem velocity_test_pairing_hasDerivAt
    (φ : ℝ³ → ℝ³) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => ∫ x : ℝ³, inner ℝ (φ x) (v x t))
      (∫ x : ℝ³, inner ℝ (φ x)
        (-fderiv ℝ (v · t₀) x (v x t₀) - gradient (p · t₀) x)) t₀ := by
  let u : ℝ × ℝ³ → ℝ³ := fun z => v z.2 z.1
  let Ω : Set (ℝ × ℝ³) := Ioi 0 ×ˢ univ
  have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  have hu : ContDiffOn ℝ ∞ u Ω :=
    h.velocity_smooth.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      (fun z hz => ⟨mem_univ _, (show 0 < z.1 from hz.1).le⟩)
  let C : ℝ → ℝ³ → ℝ³ := fun r x => fderiv ℝ u (r, x) (1, 0)
  have hC : ContinuousOn (Function.uncurry C) Ω :=
    (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hderiv (r : ℝ) (hr : 0 < r) (x : ℝ³) :
      HasDerivAt (fun s => v x s) (C r x) r := by
    have hud := (hu.differentiableOn (by simp) (r, x) ⟨hr, mem_univ x⟩).differentiableAt
      (hΩ.mem_nhds ⟨hr, mem_univ x⟩)
    simpa only [u, C, Function.comp_def, id_eq] using hud.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
  let J : Set ℝ := Icc (t₀ / 2) (t₀ + 1)
  have hJ : J ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hJpos : ∀ r ∈ J, 0 < r := by intro r hr; dsimp [J] at hr; linarith [hr.1]
  let F : ℝ → ℝ³ → ℝ := fun r x => inner ℝ (φ x) (v x r)
  let G : ℝ → ℝ³ → ℝ := fun r x => inner ℝ (φ x) (C r x)
  have hG : ContinuousOn (Function.uncurry G) (J ×ˢ tsupport φ) := by
    apply (hφ.comp continuous_snd).continuousOn.inner
    exact hC.mono (fun z hz => ⟨hJpos z.1 hz.1, mem_univ _⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hφc).exists_bound_of_continuousOn hG
  have hFcont (r : ℝ) (hr : 0 < r) : Continuous (F r) :=
    hφ.inner (h.velocity_contDiff r hr.le).continuous
  have hGcont : Continuous (G t₀) := by
    apply hφ.inner
    exact hC.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht₀, mem_univ x⟩)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (tsupport φ)) (F := F) (F' := G)
    (bound := fun _ => M) hJ
    (by
      filter_upwards [Ioi_mem_nhds ht₀] with r hr
      exact (hFcont r hr).aestronglyMeasurable)
    ((hFcont t₀ ht₀).continuousOn.integrableOn_compact hφc)
    hGcont.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hφc.measurableSet] with x hx
      intro r hr
      exact hM (r, x) ⟨hr, hx⟩)
    (integrableOn_const hφc.measure_ne_top)
    (Eventually.of_forall (fun x r hr => by
      simpa only [F, G, inner_zero_left, add_zero] using
        (hasDerivAt_const r (φ x)).inner ℝ (hderiv r (hJpos r hr) x)))
  have hFwhole : (fun r => ∫ x in tsupport φ, F r x) = fun r => ∫ x, F r x := by
    funext r
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [F, image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  have hGwhole : (∫ x in tsupport φ, G t₀ x) = ∫ x, G t₀ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [G, image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  have hCeq (x : ℝ³) : C t₀ x =
      -fderiv ℝ (v · t₀) x (v x t₀) - gradient (p · t₀) x :=
    (hderiv t₀ ht₀ x).unique (h.pointwise_euler x t₀ ht₀)
  have hd := hdiff.2
  rw [hFwhole, hGwhole] at hd
  simpa only [F, G, hCeq] using hd

/-- Pressure disappears from the test-pairing derivative when the compact
smooth vector test is divergence-free. -/
theorem velocity_solenoidal_test_pairing_hasDerivAt
    (φ : ℝ³ → ℝ³) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hdiv : ∀ x, EulerSmoothLimit.divergence φ x = 0)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ => ∫ x : ℝ³, inner ℝ (φ x) (v x t))
      (-(∫ x : ℝ³, inner ℝ (φ x) (fderiv ℝ (v · t₀) x (v x t₀)))) t₀ := by
  have hv := h.velocity_contDiff t₀ ht₀.le
  have hp := h.pressure_contDiff t₀ ht₀.le
  have hi (b : ℝ³ → ℝ³) (hb : Continuous b) :
      Integrable (fun x => inner ℝ (φ x) (b x)) := by
    apply (hφ.continuous.inner hb).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hφc (fun x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  have ha := hi (fun x => fderiv ℝ (v · t₀) x (v x t₀))
    ((hv.fderiv_right (m := ∞) (by simp)).continuous.clm_apply hv.continuous)
  have hg := hi (gradient (p · t₀)) (EulerMeanSolenoidal.contDiff_gradient hp).continuous
  have hc := EulerComparatorPressure.compact_solenoidal_pressure_pairing_zero
    φ hφ hφc hdiv (p · t₀) hp
  have heq : (∫ x : ℝ³, inner ℝ (φ x)
      (-fderiv ℝ (v · t₀) x (v x t₀) - gradient (p · t₀) x)) =
      -(∫ x : ℝ³, inner ℝ (φ x) (fderiv ℝ (v · t₀) x (v x t₀))) := by
    simp only [inner_sub_right, inner_neg_right]
    have han : Integrable (fun x => -inner ℝ (φ x)
        (fderiv ℝ (v · t₀) x (v x t₀))) := by
      simpa only [neg_one_mul] using ha.const_mul (-1)
    rw [integral_sub han hg, integral_neg, hc, sub_zero]
  have hd := h.velocity_test_pairing_hasDerivAt φ hφ.continuous hφc t₀ ht₀
  rwa [heq] at hd

end Euler.EulerExistenceAndSmoothnessR3

namespace Euler.ComparatorBridge

open EulerLpTranslation EulerMeanSolenoidal

/-- Replacing the Comparator velocity by any pointwise equal smooth `L²`
representatives preserves the tested time equation, including its clamped
interval parameterization. No time regularity of the representatives is assumed. -/
theorem comparator_clamped_compact_pairing_hasDerivAt
    {u₀ : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : EulerExistenceAndSmoothnessR3 u₀ v p) {T : ℝ} (hT : 0 < T)
    (A : Icc (0 : ℝ) T → SmoothL2Field Space)
    (hA : ∀ s, (A s).field = (v · s))
    (g : L2) (φ : Space → Space)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφdiv : ∀ x, EulerSmoothLimit.divergence φ x = 0)
    (hg : (g : Space → Space) =ᵐ[volume] φ)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => inner ℝ g (A (projIcc 0 T hT.le r)).toLp)
      (-(∫ x, inner ℝ (φ x) (fderiv ℝ (v · t) x (v x t)))) t := by
  have hd := h.velocity_solenoidal_test_pairing_hasDerivAt φ hφ hφc hφdiv t ht.1
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  rw [projIcc_of_mem hT.le ⟨hr.1.le, hr.2.le⟩, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg, (A ⟨r, hr.1.le, hr.2.le⟩).toLp_ae] with x hgx hAx
  rw [hgx, hAx, hA]

end Euler.ComparatorBridge
