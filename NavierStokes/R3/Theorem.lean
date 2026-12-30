module
public import NavierStokes.R3.ActualCandidate
public import NavierStokes.R3.CandidateBreakdown
public import NavierStokes.R3.CompactComparisonBounds
public import NavierStokes.R3.ComparisonGronwall
public import NavierStokes.R3.ComparisonYoung
public import NavierStokes.R3.FourierConvolution
public import NavierStokes.R3.GaussianMoments
public import NavierStokes.R3.HarmonicTestFunctionals
public import NavierStokes.R3.HeatKernelFubini
public import NavierStokes.R3.HilbertFunctionalExtension
public import NavierStokes.R3.LocalizedLaplacian
public import NavierStokes.R3.LocalizedTensorBounds
public import NavierStokes.R3.LocalizedTransport
public import NavierStokes.R3.PairedKernelBound
public import NavierStokes.R3.PressureFlux
public import NavierStokes.R3.RieszL2Bounds
public import NavierStokes.R3.SchwartzCompactApproximation
public import NavierStokes.R3.SchwartzParseval
public import NavierStokes.R3.TemporalTestUniqueness
public import NavierStokes.R3.WeakFourierUniqueness
public import NavierStokes.R3.WeakTimeContinuity
public import NavierStokes.R3.WeightedInterpolation
public import NavierStokes.R3.WholeSpaceEnergyLimit
public import NavierStokes.R3.ViscosityScaling
public import NavierStokes.R3.SpatialSupportScaling
public import NavierStokes.R3.IntegratedDissipation
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Theorem 1.1: unconditional whole-space forced Navier–Stokes blowup

The actual selected construction supplies the viscosity-one fields. Spatial
rescaling gives every positive viscosity while retaining singular time one,
compact support in strictly positive time for the force, and one kinetic-energy
bound for all times before the singularity. Whole-space comparison excludes a
global smooth finite-energy solution with the same prescribed force and datum.
-/

noncomputable section

open Set MeasureTheory

namespace NavierStokesR3

open ProblemStatement ViscosityScaling

/-- The full paper conclusion, together with the initial time interval on
which the constructed velocity is at rest. No construction hypotheses remain. -/
theorem theorem_1_1_with_initial_rest (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      ∀ t : ℝ, |t| ≤ 3 / 8 → ∀ x : Space,
        u (t, x) = 0 ∧ p (t, x) = 0 := by
  obtain ⟨u, p, f, K, hc, hzero⟩ := ActualCandidate.selected_candidate_one_with_initial_rest
  refine ⟨scaledVelocity ν u, scaledPressure ν p, scaledVelocity ν f,
    (fun x : Space => Real.sqrt ν • x) '' K, candidate_at_viscosity hc hν, ?_, ?_⟩
  · rintro ⟨v⟩
    exact hc.no_global_solution_one ⟨normalized_global_solution hν v⟩
  · intro t ht x
    constructor
    · change Real.sqrt ν • u (t, (Real.sqrt ν)⁻¹ • x) = 0
      rw [(hzero t ht _).1, smul_zero]
    · change ν • p (t, (Real.sqrt ν)⁻¹ • x) = 0
      rw [(hzero t ht _).2, smul_zero]

/-- Theorem 1.1, with all properties of the same velocity, pressure, force,
and compact support witnessed simultaneously, for every positive viscosity. -/
theorem theorem_1_1 : ProblemStatement.breakdownStatement := by
  intro ν hν
  obtain ⟨u, p, f, K, hc, hg, _⟩ := theorem_1_1_with_initial_rest ν hν
  exact ⟨u, p, f, K, hc, hg⟩

end NavierStokesR3
