module
public import NavierStokes.CompactSpatialForceDecay
import Batteries.Recycling.RBTree.Basic
import Lean.Elab.Tactic.RCases
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Archimedean.Class
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Galois.Topology
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
import Mathlib.CategoryTheory.Preadditive.CommGrp_
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.Tiling.Tile
import Mathlib.Computability.Language
import Mathlib.Computability.PartrecCode
import Mathlib.Data.FinEnum
import Mathlib.Data.Finmap
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PSigma.Order
import Mathlib.Data.Semiquot
import Mathlib.Data.Sigma.Order
import Mathlib.Data.WSeq.Basic
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.IsPerfect
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.ModelTheory.Topology.Types
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Order.Booleanisation
import Mathlib.Order.Category.PartOrdEmb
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
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.IdealFilter.Topology
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.Spectrum.Maximal.Topology
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
import Mathlib.Topology.Algebra.Constructions.DomMulAct
import Mathlib.Topology.Algebra.ContinuousAffineMap.Topology
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Localization
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.Topology.Category.Compactum
import Mathlib.Topology.Category.FinTopCat
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Filter
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Instances.TrivSqZeroExt
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.List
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
import Std.Time.DateTime.Timestamp
public import NavierStokes.PeriodicResidualLimits
import NavierStokes.ResidualRegularity
public import NavierStokes.TimeLocalization
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The compact whole-space fields behind the periodic construction

Keep the cut potential, direct field, and pressure before periodization.
They agree locally with the periodic fields on the inner cube, and vanish
outside the fixed support cylinder. A second, larger cutoff applied to the
already extended smooth force gives a force on `ℝ³` with compact spatial
support. Locality of the derivatives proves the exact equation.

This construction makes no uniqueness assertion about comparison solutions.
-/

noncomputable section

namespace NavierStokes.R3CompactCandidate

open Set Filter ProblemStatement SpatialLocalization
open scoped ContDiff Topology

/-- The whole-space candidate conditions needed for option (C). -/
structure Properties (u : VelocityField) (p : PressureField) (f : VelocityField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  force_smooth : ContDiffOn ℝ ∞ f futureDomain
  velocity_support : ∃ K : Set Space, IsCompact K ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, x ∉ K → u (t, x) = 0
  pressure_support : ∃ K : Set Space, IsCompact K ∧
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, x ∉ K → p (t, x) = 0
  force_support : ∃ K : Set Space, IsCompact K ∧ CompactSpatialForceDecay.SupportedIn K f
  zero_initial_velocity : ∀ x, u (0, x) = 0
  force_time_support : CompactFutureTimeSupport f
  divergence_free : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, navierStokesResidual u p t x = f (t, x)
  speed_unbounded : SpeedUnboundedAtOne u

def outerCutoff (x : Space) : ℝ := spatialCutoff ((1 / 2 : ℝ) • x)

def outerSupport : Set Space := (fun x : Space => (2 : ℝ) • x) '' supportCylinder

theorem outerSupport_compact : IsCompact outerSupport :=
  isCompact_supportCylinder.image (by fun_prop)

theorem outerCutoff_smooth : ContDiff ℝ ∞ outerCutoff :=
  spatialCutoff_contDiff.comp (by fun_prop)

theorem outerCutoff_one {x : Space} (hx : x ∈ supportCylinder) : outerCutoff x = 1 := by
  have hr := hx.1
  have hz := hx.2
  change radialSquare x ≤ 1 / 16 at hr
  have hrad : |16 * radialSquare ((1 / 2 : ℝ) • x)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (radialSquare_nonneg _))]
    simp only [radialSquare, PiLp.smul_apply, smul_eq_mul] at hr ⊢
    linarith
  have hax : |4 * ((1 / 2 : ℝ) • x) 2| ≤ 1 / 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
    norm_num
    linarith
  exact congrArg₂ (· * ·) (SmoothCutoffs.cutoff_one_of_abs_le hrad)
    (SmoothCutoffs.cutoff_one_of_abs_le hax) |>.trans (one_mul 1)

theorem outerCutoff_zero_outside {x : Space} (hx : x ∉ outerSupport) : outerCutoff x = 0 := by
  by_contra h
  have hm : (1 / 2 : ℝ) • x ∈ supportCylinder := spatialCutoff_support_subset h
  apply hx
  refine ⟨(1 / 2 : ℝ) • x, hm, ?_⟩
  simp [smul_smul]

theorem outerCutoff_ne_zero_inner {x : Space} (hx : outerCutoff x ≠ 0) :
    x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  have hm : (1 / 2 : ℝ) • x ∈ supportCylinder := spatialCutoff_support_subset hx
  intro i
  have hb := supportCylinder_coordinate_bound hm i
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul] at hb
  norm_num at hb
  change |x i| < 1 - 1 / 4
  linarith

theorem supportCylinder_inner {x : Space} (hx : x ∈ supportCylinder) :
    x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  have hb := supportCylinder_coordinate_bound hx i
  change |x i| < 1 - 1 / 4
  linarith

def compactForce (f : VelocityField) : VelocityField := fun z => outerCutoff z.2 • f z

theorem compactForce_smooth {f : VelocityField} (hf : ContDiffOn ℝ ∞ f futureDomain) :
    ContDiffOn ℝ ∞ (compactForce f) futureDomain :=
  (outerCutoff_smooth.comp contDiff_snd).contDiffOn.smul hf

theorem compactForce_supported (f : VelocityField) :
    CompactSpatialForceDecay.SupportedIn outerSupport (compactForce f) := by
  intro t ht x hx
  simp [compactForce, outerCutoff_zero_outside hx]

theorem compactForce_time_support {f : VelocityField} (hf : CompactFutureTimeSupport f) :
    CompactFutureTimeSupport (compactForce f) := by
  obtain ⟨T, hT, hz⟩ := hf
  exact ⟨T, hT, fun t ht x => by simp [compactForce, hz t ht x]⟩

theorem eventually_zero_outside {V : Type*} [Zero V] {g : SpaceTime → V}
    (hg : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    {z : SpaceTime} (hz : z.2 ∉ supportCylinder) : g =ᶠ[𝓝 z] (fun _ => 0) := by
  have hn : {z : SpaceTime | z.2 ∉ supportCylinder} ∈ 𝓝 z :=
    (isClosed_supportCylinder.isOpen_compl.preimage continuous_snd).mem_nhds hz
  filter_upwards [hn] with y hy
  exact hg y.1 y.2 hy

theorem local_model_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g G : SpaceTime → V} (hG : ContDiffOn ℝ ∞ G preSingularDomain)
    (hs : ∀ t x, x ∉ supportCylinder → g (t, x) = 0)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
      G =ᶠ[𝓝 z] g) : ContDiffOn ℝ ∞ g preSingularDomain := by
  intro z hz
  by_cases hx : z.2 ∈ supportCylinder
  · exact (hG z hz).congr_of_eventuallyEq
      ((he z (supportCylinder_inner hx)).symm.filter_mono nhdsWithin_le_nhds)
      (he z (supportCylinder_inner hx)).self_of_nhds.symm
  · exact contDiffWithinAt_const.congr_of_eventuallyEq
      ((eventually_zero_outside hs hx).filter_mono nhdsWithin_le_nhds) (hs z.1 z.2 hx)

theorem local_model_divergence {u U : VelocityField}
    (hs : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) →
      U =ᶠ[𝓝 z] u) {t : ℝ}
    (hd : ∀ x, spatialDivergence U t x = 0) : ∀ x, spatialDivergence u t x = 0 := by
  intro x
  by_cases hx : x ∈ supportCylinder
  · unfold spatialDivergence spatialDerivative
    rw [ResidualRegularity.space_fderiv_congr (he (t, x) (supportCylinder_inner hx)).symm]
    exact hd x
  · unfold spatialDivergence spatialDerivative
    rw [ResidualRegularity.space_fderiv_congr (eventually_zero_outside hs (z := (t, x)) hx)]
    simp

theorem local_model_equation {u U : VelocityField} {p P : PressureField} {f : VelocityField}
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p)
    {t : ℝ} (hNS : ∀ x, navierStokesResidual U P t x = f (t, x)) :
    ∀ x, navierStokesResidual u p t x = compactForce f (t, x) := by
  intro x
  by_cases hx : x ∈ supportCylinder
  · have hi := supportCylinder_inner hx
    rw [← ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi), hNS]
    simp [compactForce, outerCutoff_one hx]
  · have hzero := ResidualRegularity.residual_eq_zero_of_eventually_zero
      (eventually_zero_outside hu (z := (t, x)) hx)
      (eventually_zero_outside hp (z := (t, x)) hx)
    rw [hzero]
    by_cases hχ : outerCutoff x = 0
    · simp [compactForce, hχ]
    · have hi := outerCutoff_ne_zero_inner hχ
      have he := ResidualRegularity.residual_congr (heu (t, x) hi) (hep (t, x) hi)
      rw [hNS, hzero] at he
      simp [compactForce, he]

theorem local_model_unbounded {u U : VelocityField}
    (hper : UnitSpatialPeriodsOn (Ico (0 : ℝ) 1) U)
    (he : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hb : SpeedUnboundedAtOne U) : SpeedUnboundedAtOne u := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hb M hM δ hδ
  let y := PeriodicResidualLimits.representative x
  have hperiods : UnitSpatialPeriodsOn univ (fun z : SpaceTime => U (t, z.2)) :=
    fun _ _ z i => hper t ⟨ht.1.le, ht.2⟩ z i
  have heq : U (t, y) = U (t, x) :=
    (CompactForceDecay.periodic_integerShift hperiods t
      (PeriodicResidualLimits.nearestIndex x)).sub_eq x
  have hlocal : U (t, y) = u (t, y) :=
    (he (t, y) (PeriodicResidualLimits.representative_mem_innerCube x)).self_of_nhds
  exact ⟨t, y, ht, hnear, by rwa [← hlocal, heq]⟩

/-- Extract a compact whole-space candidate from its periodic local model. -/
theorem of_periodic_local_model {u U : VelocityField} {p P : PressureField} {f : VelocityField}
    (h : CandidateProperties U P f)
    (hu : ∀ t x, x ∉ supportCylinder → u (t, x) = 0)
    (hp : ∀ t x, x ∉ supportCylinder → p (t, x) = 0)
    (heu : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → U =ᶠ[𝓝 z] u)
    (hep : ∀ z : SpaceTime, z.2 ∈ PeriodicLocalization.innerCube (1 / 4) → P =ᶠ[𝓝 z] p) :
    Properties u p (compactForce f) := by
  refine ⟨local_model_smooth h.velocity_smooth hu heu,
    local_model_smooth h.pressure_smooth hp hep, compactForce_smooth h.force_smooth,
    ⟨supportCylinder, isCompact_supportCylinder, fun t _ => hu t⟩,
    ⟨supportCylinder, isCompact_supportCylinder, fun t _ => hp t⟩,
    ⟨outerSupport, outerSupport_compact, compactForce_supported f⟩, ?_,
    compactForce_time_support h.force_time_support,
    fun t ht => local_model_divergence hu heu (h.divergence_free t ht),
    fun t ht => local_model_equation hu hp heu hep (h.navier_stokes t ht),
    local_model_unbounded h.velocity_periodic heu h.speed_unbounded⟩
  intro x
  by_cases hx : x ∈ supportCylinder
  · rw [← (heu (0, x) (supportCylinder_inner hx)).self_of_nhds]
    exact h.zero_initial_velocity x
  · exact hu 0 x hx

def velocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z => cutVelocity A z + cutPotential B z)

def pressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (cutPressure P)

def periodicVelocity (A B : VelocityField) : VelocityField :=
  TimeLocalization.activatedVelocity (fun z => SpatialLocalization.periodicVelocity A z +
    PeriodicLocalization.periodize (cutPotential B) z)

def periodicPressure (P : PressureField) : PressureField :=
  TimeLocalization.activatedPressure (SpatialLocalization.periodicPressure P)

theorem velocity_supported (A B : VelocityField) (t : ℝ) (x : Space)
    (hx : x ∉ supportCylinder) : velocity A B (t, x) = 0 := by
  have hv : cutVelocity A (t, x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => cutVelocity A (t, y))
      (fun hm => hx (cutVelocity_tsupport A t hm))
  have hc : spatialCutoff x = 0 := by
    by_contra hn
    exact hx (spatialCutoff_support_subset hn)
  simp [velocity, TimeLocalization.activatedVelocity, cutPotential, hv, hc]

theorem pressure_supported (P : PressureField) (t : ℝ) (x : Space)
    (hx : x ∉ supportCylinder) : pressure P (t, x) = 0 := by
  have hc : spatialCutoff x = 0 := by
    by_contra hn
    exact hx (spatialCutoff_support_subset hn)
  simp [pressure, TimeLocalization.activatedPressure, cutPressure, hc]

theorem velocity_locally_eq (A B : VelocityField) (z : SpaceTime)
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicVelocity A B =ᶠ[𝓝 z] velocity A B := by
  have he := (SpatialLocalization.periodicVelocity_eventuallyEq_cut A hz).add
    (PeriodicLocalization.periodize_eventuallyEq (cutPotential_supported B) hz)
  filter_upwards [he] with w hw
  change SmoothCutoffs.timeSwitch w.1 • _ = SmoothCutoffs.timeSwitch w.1 • _
  exact congrArg (fun v : Space => SmoothCutoffs.timeSwitch w.1 • v) hw

theorem pressure_locally_eq (P : PressureField) (z : SpaceTime)
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicPressure P =ᶠ[𝓝 z] pressure P := by
  filter_upwards [SpatialLocalization.periodicPressure_eventuallyEq_cut P hz] with w hw
  exact congrArg (fun p : ℝ => SmoothCutoffs.timeSwitch w.1 * p) hw

/-- Use the very same three raw sums retained by `selected_witness`; no
new singular-field existence hypothesis is needed. -/
theorem of_localized_fields {A B : VelocityField} {P : PressureField} {f : VelocityField}
    (h : CandidateProperties (periodicVelocity A B) (periodicPressure P) f) :
    Properties (velocity A B) (pressure P) (compactForce f) :=
  of_periodic_local_model h (velocity_supported A B) (pressure_supported P)
    (velocity_locally_eq A B) (pressure_locally_eq P)

end NavierStokes.R3CompactCandidate
