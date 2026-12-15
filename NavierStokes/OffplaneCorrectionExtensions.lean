module
public import NavierStokes.AnnularEndpoint
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import NavierStokes.AlignedProfileSpectralCone
public import NavierStokes.BlowupImplication
public import NavierStokes.EdgeWeightJets
public import NavierStokes.HeatTailHistoryLimits
public import NavierStokes.NaturalCore
public import NavierStokes.PhysicalCopyBounds
public import NavierStokes.SimilarityApproach
public import NavierStokes.TailGaugePotential
public import NavierStokes.ZerothStressIdentity
public import NavierStokes.VariableGaugeMean
public import NavierStokes.PeriodicPhaseAssembly
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Primitive correction formulas at a nonzero axial endpoint

The positive stable branch of the similarity coordinate continues across
`T = 0` when `Z ≠ 0`.  This file uses that branch in the actual moving-radius
mean operations.  Agreement of primitive data is on whole slow fibers,
because radial and torus integrals are nonlocal on each such fiber.
-/

noncomputable section

namespace NavierStokes.OffplaneCorrectionExtensions

open Set Filter Function
open scoped Topology ContDiff BigOperators

abbrev Slow := PressureStream.Plane
abbrev Lift := PressureStream.Lift Slow
noncomputable def stableQ (coord : ℝ) (s : Slow) : ℝ :=
  (PositiveRepresentatives.stableInverse coord s).1

noncomputable def stableLength (coord : ℝ) (s : Slow) : ℝ := Real.sqrt (stableQ coord s)

theorem stableQ_pos {coord : ℝ} {s : Slow}
    (hs : s ∈ PositiveRepresentatives.stableTarget coord) : 0 < stableQ coord s :=
  (PositiveRepresentatives.stableInverse_spec hs).1.1

theorem stableQ_contDiffAt {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1) {s : Slow}
    (hs : s ∈ PositiveRepresentatives.stableTarget coord) : ContDiffAt ℝ ∞ (stableQ coord) s :=
  (PositiveRepresentatives.stableInverse_smoothAt hc.le hc1.le hs).fst

theorem stableLength_pos {coord : ℝ} {s : Slow}
    (hs : s ∈ PositiveRepresentatives.stableTarget coord) : 0 < stableLength coord s :=
  Real.sqrt_pos.mpr (stableQ_pos hs)

theorem stableLength_contDiffAt {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1) {s : Slow}
    (hs : s ∈ PositiveRepresentatives.stableTarget coord) :
    ContDiffAt ℝ ∞ (stableLength coord) s :=
  (stableQ_contDiffAt hc hc1 hs).sqrt (stableQ_pos hs).ne'

theorem stableLength_contDiffOn {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1) :
    ContDiffOn ℝ ∞ (stableLength coord) (PositiveRepresentatives.stableTarget coord) :=
  fun _ hs => (stableLength_contDiffAt hc hc1 hs).contDiffWithinAt

theorem stableQ_eq_coordinateQ {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    {s : Slow} (hs : 0 < s.1) : stableQ coord s = SimilarityCoordinates.coordinateQ coord s := congrArg Prod.fst (PositiveRepresentatives.stableInverse_eq_inverseMap hc hc1 hs)

theorem stableLength_eq_qLength {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    {s : Slow} (hs : 0 < s.1) : stableLength coord s = VariableGaugeMean.qLength coord s := congrArg Real.sqrt (stableQ_eq_coordinateQ hc hc1 hs)

/-- A neighborhood on which the moving radial interval has fixed positive
inner and finite outer bounds.  These bounds are constructed from the
actual stable branch below. -/
structure Window (coord a b : ℝ) where
  carrier : Set Slow
  isOpen : IsOpen carrier
  stable : carrier ⊆ PositiveRepresentatives.stableTarget coord
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt_upper : lower < upper
  left : ∀ s ∈ carrier, lower ≤ stableLength coord s * a
  right : ∀ s ∈ carrier, stableLength coord s * b ≤ upper

namespace Window

variable {coord a b : ℝ} (W : Window coord a b)

theorem length_pos {s : Slow} (hs : s ∈ W.carrier) : 0 < stableLength coord s :=
  stableLength_pos (W.stable hs)

theorem length_smooth (hc : 0 < coord) (hc1 : coord < 1) :
    ContDiffOn ℝ ∞ (stableLength coord) W.carrier :=
  (stableLength_contDiffOn hc hc1).mono W.stable

theorem fixed_support {f : Lift → ℝ}
    (hf : VariableGaugeMean.SupportedGauge a b (stableLength coord) W.carrier f) :
    PhysicalMeanDomain.SupportedOn W.lower W.upper W.carrier f := by
  intro p hp hn
  exact ⟨(W.left _ hp).trans (hf p hp hn).1, (hf p hp hn).2.trans (W.right _ hp)⟩

end Window

/-- Positive time is restricted only in the agreement assertion.  The
continued formulas themselves are defined on the full stable neighborhood. -/
noncomputable def positiveSlow : Set Slow := {s | 0 < s.1}

def FiberAgreement {V : Type*} (U : Set Slow) (F f : Lift → V) : Prop :=
  EqOn F f (PhysicalMeanDomain.slowDomain (U ∩ positiveSlow))

theorem FiberAgreement.fiber {V : Type*} {U : Set Slow} {F f : Lift → V}
    (h : FiberAgreement U F f) {s : Slow} (hs : s ∈ U) (ht : 0 < s.1) :
    ∀ r Y, F (r, (s, Y)) = f (r, (s, Y)) :=
  fun _ _ => h ⟨hs, ht⟩

namespace Window

variable {coord a b : ℝ} (W : Window coord a b)
    (hc : 0 < coord) (hc1 : coord < 1)

include hc hc1

theorem compactPrimitive_smooth (ha : 0 < a) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (M : ℝ) (v : Slow) {f : Lift → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain W.carrier))
    (hs : VariableGaugeMean.SupportedGauge a b (stableLength coord) W.carrier f) :
    ContDiffOn ℝ ∞ (VariableGaugeMean.compactPrimitive d a b M (stableLength coord) v f)
      (PhysicalMeanDomain.slowDomain W.carrier) :=
  VariableGaugeMean.compactPrimitive_contDiffOn W.lower_pos W.lower_lt_upper ha hab hd v
    W.isOpen (W.length_smooth hc hc1) (fun _ hs => W.length_pos hs) W.left W.right hf hs

theorem pressureSource_smooth (hab : a < b) {f : Lift → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain W.carrier))
    (hs : VariableGaugeMean.SupportedGauge a b (stableLength coord) W.carrier f) :
    ContDiffOn ℝ ∞ (VariableGaugeMean.pressureSource a b hab (stableLength coord) f)
      (PhysicalMeanDomain.slowDomain W.carrier) :=
  hf.sub ((VariableGaugeMean.density_contDiffOn hab (W.length_smooth hc hc1)
    (fun _ hs => W.length_pos hs)).mul
      (PhysicalMeanDomain.liftedPressureMass_contDiffOn W.isOpen hf (W.fixed_support hs)))

theorem meanPressure_smooth (ha : 0 < a) (hab : a < b) {d : ℝ} (hd : 0 < d)
    (M : ℝ) (v : Slow) {f : Lift → ℝ}
    (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain W.carrier))
    (hs : VariableGaugeMean.SupportedGauge a b (stableLength coord) W.carrier f) :
    ContDiffOn ℝ ∞ (VariableGaugeMean.meanPressure d a b M hab (stableLength coord) v f)
      (PhysicalMeanDomain.slowDomain W.carrier) :=
  W.compactPrimitive_smooth hc hc1 ha hab hd M v
    (W.pressureSource_smooth hc hc1 hab hf hs)
    (VariableGaugeMean.pressureSource_supported hab (fun _ hs => W.length_pos hs) hs)

end Window

section ExactAgreement

variable {coord : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    {U : Set Slow} {F f : Lift → ℝ} (he : FiberAgreement U F f)

include hc hc1 he

theorem compactPrimitive_agreement (d a b M : ℝ) (v : Slow) :
    FiberAgreement U (VariableGaugeMean.compactPrimitive d a b M (stableLength coord) v F)
      (VariableGaugeMean.compactPrimitive d a b M (VariableGaugeMean.qLength coord) v f) := by
  intro p hp
  dsimp only [VariableGaugeMean.compactPrimitive]
  rw [stableLength_eq_qLength hc hc1 hp.2]
  exact PhysicalMeanDomain.physicalCompact_fiberLocal d _ _ M v F f p.2.1
    (he.fiber hp.1 hp.2) p.1 p.2.2

theorem pressureSource_agreement (a b : ℝ) (hab : a < b) :
    FiberAgreement U (VariableGaugeMean.pressureSource a b hab (stableLength coord) F)
      (VariableGaugeMean.pressureSource a b hab (VariableGaugeMean.qLength coord) f) := by
  intro p hp
  have hm : PressureStream.pressureMass F p.2.1 = PressureStream.pressureMass f p.2.1 :=
    PhysicalMeanDomain.liftedPressureMass_fiberLocal F f p.2.1 (he.fiber hp.1 hp.2) p.1 p.2.2
  dsimp only [VariableGaugeMean.pressureSource, VariableGaugeMean.density,
    VariableGaugeMean.radialRatio]
  rw [he hp, hm, stableLength_eq_qLength hc hc1 hp.2]

theorem meanPressure_agreement (d a b M : ℝ) (hab : a < b) (v : Slow) :
    FiberAgreement U (VariableGaugeMean.meanPressure d a b M hab (stableLength coord) v F)
      (VariableGaugeMean.meanPressure d a b M hab (VariableGaugeMean.qLength coord) v f) :=
  compactPrimitive_agreement hc hc1 (pressureSource_agreement hc hc1 he a b hab) d a b M v

end ExactAgreement

/-- A full-fiber primitive continuation.  Constructors below obtain such
data from explicit positive-q models, then preserve it through the actual
nonlocal mean operations. -/
structure SupportedContinuation {coord a b : ℝ} (W : Window coord a b) (f : Lift → ℝ) where
  value : Lift → ℝ
  smooth : ContDiffOn ℝ ∞ value (PhysicalMeanDomain.slowDomain W.carrier)
  supported : VariableGaugeMean.SupportedGauge a b (stableLength coord) W.carrier value
  agrees : FiberAgreement W.carrier value f

namespace SupportedContinuation

variable {coord a b : ℝ} {W : Window coord a b} (hc : 0 < coord) (hc1 : coord < 1)

noncomputable def pressure {f : Lift → ℝ} (e : SupportedContinuation W f)
    (ha : 0 < a) (hab : a < b) {d : ℝ} (hd : 0 < d) (M : ℝ) (v : Slow) :
    SupportedContinuation W
      (VariableGaugeMean.meanPressure d a b M hab (VariableGaugeMean.qLength coord) v f) where
  value := VariableGaugeMean.meanPressure d a b M hab (stableLength coord) v e.value
  smooth := W.meanPressure_smooth hc hc1 ha hab hd M v e.smooth e.supported
  supported := VariableGaugeMean.compactPrimitive_supportedGauge ha hab hd (stableLength coord) v
    W.isOpen (fun _ hs => W.length_pos hs) (W.pressureSource_smooth hc hc1 hab e.smooth e.supported)
    (VariableGaugeMean.pressureSource_supported hab (fun _ hs => W.length_pos hs) e.supported)
  agrees := meanPressure_agreement hc hc1 e.agrees d a b M hab v

end SupportedContinuation

namespace SupportedContinuation

variable {coord a b : ℝ} {W : Window coord a b}

end SupportedContinuation

section ReferenceODE

variable {P Q V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end ReferenceODE

section ContinuedReferenceODE

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end ContinuedReferenceODE

section ContinuedPhase

end ContinuedPhase

section FullReferenceCarrier

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

end FullReferenceCarrier

section RankModels

end RankModels

section PhysicalFields

abbrev Space := ProblemStatement.Space
abbrev SpaceTime := ProblemStatement.SpaceTime

namespace SupportedContinuation

variable {coord a b : ℝ} {W : Window coord a b} {f : Lift → ℝ}

end SupportedContinuation

end PhysicalFields

section DiagonalCutoffs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def physicalQExtension (h : ℝ) (w : SpaceTime) : ℝ :=
  (EndpointCoordinates.cartesianExtension h w).1

theorem physicalQExtension_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {w : SpaceTime} (ht : w.1 < 1) : physicalQExtension h w = PhysicalWaveSum.physicalQ h w :=
  congrArg Prod.fst (EndpointCoordinates.cartesianExtension_eq_physical hh hh1 ht)

/-- Only finitely many stages survive near a positive-q endpoint.  Their
extensions are combined with the same scalar cutoffs and the same schedule.
The preceding model/mean constructors supply the finite-stage extensions. -/
theorem diagonal_extension {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {F : ℕ → SpaceTime → V}
    {x : Space} (hx : x 2 ≠ 0)
    (he : ∀ j, Nonempty (JointResidualLimits.OneSidedExtension (F j) x)) :
    Nonempty (JointResidualLimits.OneSidedExtension
      (SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F) x) := by
  classical
  obtain ⟨U, hU, hxU, hUD, _, _, hqU⟩ := EndpointCoordinates.cartesian_endpoint_neighborhood hh hh1 hx
  obtain ⟨N, hN⟩ := SmoothCutoffs.scaledCutoffs_zero_on_common_neighborhood a ha
    (EndpointCoordinates.endpointRoot_pos (2 * h) hx)
  let e : ∀ j, JointResidualLimits.OneSidedExtension (F j) x := fun j => Classical.choice (he j)
  let D : Set SpaceTime := U ∩ ⋂ j ∈ Finset.range N, (e j).domain
  have hD : IsOpen D := hU.inter (isOpen_biInter_finset fun j _ => (e j).isOpen)
  have hxD : (1, x) ∈ D := ⟨hxU, mem_iInter.mpr fun j => mem_iInter.mpr fun _ => (e j).mem⟩
  have hsub (j : ℕ) (hj : j ∈ Finset.range N) : D ⊆ (e j).domain :=
    fun w hw => mem_iInter.mp (mem_iInter.mp hw.2 j) hj
  have hq : ContDiffOn ℝ ∞ (physicalQExtension h) D :=
    (EndpointCoordinates.cartesianExtension_smoothOn hh hh1).fst.mono (fun _ hw => hUD hw.1)
  refine ⟨{
    value := fun w => ∑ j ∈ Finset.range N,
      SmoothCutoffs.scaledCutoff (a j) (physicalQExtension h w) • (e j).value w
    domain := D
    isOpen := hD
    mem := hxD
    smooth := ?_
    agrees := ?_ }⟩
  · apply ContDiffOn.sum
    intro j hj
    exact ((SmoothCutoffs.scaledCutoff_contDiff (a j)).comp_contDiffOn hq).smul
      ((e j).smooth.mono (hsub j hj))
  · intro w hw
    have hqt := physicalQExtension_eq hh hh1 hw.2.1
    have hlow : EndpointCoordinates.endpointRoot (2 * h) (x 2) / 2 < PhysicalWaveSum.physicalQ h w := by
      rw [← hqt]
      exact (hqU w hw.1.1).1
    have hsum : SolenoidalDiagonal.potentialSum a (PhysicalWaveSum.physicalQ h) F w =
        ∑ j ∈ Finset.range N, SolenoidalDiagonal.cutStage a (PhysicalWaveSum.physicalQ h) F j w := by
      apply tsum_eq_sum
      intro j hj
      simp only [SolenoidalDiagonal.cutStage, hN j
        (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj)) _ hlow, zero_smul]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j hj
    change SmoothCutoffs.scaledCutoff (a j) (physicalQExtension h w) • (e j).value w =
      SmoothCutoffs.scaledCutoff (a j) (PhysicalWaveSum.physicalQ h w) • F j w
    rw [hqt, (e j).agrees ⟨hsub j hj hw.1, hw.2⟩]

end DiagonalCutoffs

end NavierStokes.OffplaneCorrectionExtensions
