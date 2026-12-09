module

public import NavierStokes.R3.CompactComparisonBounds
public import NavierStokes.R3.WholeSpaceComparisonClosure
public import NavierStokes.R3.PressureFlux
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Whole-space finite-energy comparison

The reference velocity has one compact spatial support throughout the closed
time interval. The competing velocity has only smoothness and a uniform
finite-energy bound. No growth, decay, support or derivative bound is assumed
for the competing pressure or velocity. The pressure flux estimate is derived
from the actual equation by the imported pressure recovery and commutator
theorems.
-/


noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace NavierStokesR3.WholeSpaceUniqueness
open scoped ContDiff

open ProblemStatement Comparison
open NavierStokes.ProblemStatement (spatialDivergence)
open NavierStokes.PeriodicUniqueness (spatial_smooth)

/-- Whole-space comparison on a positive closed time interval. Finite energy
of the reference velocity is a consequence of its compact spatial support. -/
theorem classical_uniqueness_on_Icc {T} (hT : 0 < T)
    {u v : VelocityField} {p q : PressureField} {K : Set Space}
    (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x => u (t, x)) ⊆ K)
    (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      navierStokesResidual 1 u p t x = navierStokesResidual 1 v q t x)
    (hzero : ∀ x, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) := by
  have heu := CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab hu hK hsupp
  let H : PressureRecovery.Hypotheses T u v p q :=
    ⟨hT, hu, hv, hp, hq, hdu, hdv, (fun t ht x => by simpa using hNS t ht x), heu, hev⟩
  have hum : ∀ t ∈ Icc (0 : ℝ) T,
      AEStronglyMeasurable (fun x => u (t, x)) volume :=
    fun t ht => (spatial_smooth hu ht).continuous.aestronglyMeasurable
  have hvm : ∀ t ∈ Icc (0 : ℝ) T,
      AEStronglyMeasurable (fun x => v (t, x)) volume :=
    fun t ht => (spatial_smooth hv ht).continuous.aestronglyMeasurable
  obtain ⟨M, hM0, hM⟩ := uniformFiniteEnergy_lpNorm_two_bound
    (fun t ht => (hum t ht).sub (hvm t ht)) (uniformFiniteEnergy_sub hum hvm heu hev)
  obtain ⟨U, hU0, hU⟩ := CompactComparisonBounds.exists_lpNorm_three_bound
    hu.continuousOn hK hsupp
  obtain ⟨G₀, hG₀, hB⟩ := uniformFiniteEnergy_tensorDiff_lpNorm_one_bound hum hvm heu hev
  obtain ⟨CP, hCP, hA⟩ := PressureFlux.exists_uniform_actual_pressure_flux_bound
    H M U G₀ hM0 hU0 hG₀ hM hU hB
  obtain ⟨G, hG0, hG⟩ := CompactComparisonBounds.exists_gradient_bound hT hu hK hsupp
  obtain ⟨R₀, _hR₀, hC⟩ := CompactComparisonBounds.exists_radius_weight_derivative_zero hK hsupp
  apply WholeSpaceComparisonClosure.eq_of_pressure_flux_bound
    hT.le hM0 hG0 hCP hu hv hp hq
    (fun t ht => (hM t ht).1) (fun t ht => (hM t ht).2) hG hdu hdv hNS hzero hC
  intro R hR t ht
  simpa [WholeSpaceComparisonClosure.pressureEnvelope, neg_div] using hA R hR t ht

/-- A global smooth solution with uniformly finite kinetic energy must agree
with the candidate at every time strictly before one. -/
theorem candidate_global_agrees_before_one {u} {p}
    {f} {K} (h : CandidateProperties 1 u p f K)
    (v : GlobalFiniteEnergySolution 1 f) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, u (t, x) = v.velocity (t, x) := by
  intro t ht
  have hA : slab 0 t ⊆ futureDomain := by
    intro z hz
    exact ⟨hz.1.1, hz.2⟩
  exact (fun {u : VelocityField} {p : PressureField}
      {f : VelocityField} {K : Set Space} h
      {T : ℝ} (hT : T < 1) {v : VelocityField} {q : PressureField}
      (hv : ContDiffOn ℝ ∞ v (slab 0 T))
      (hq : ContDiffOn ℝ ∞ q (slab 0 T))
      (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
      (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence v t x = 0)
      (hC : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, navierStokesResidual 1 v q t x = f (t, x))
      (hB : ∀ x, v (0, x) = 0) ↦ show ∀ t ∈ Icc (0 : ℝ) T, ∀ x, u (t, x) = v (t, x) by
      by_cases hT0 : 0 < T
      · have hA : slab 0 T ⊆ preSingularDomain := by
          intro z hz
          exact ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩
        apply classical_uniqueness_on_Icc hT0 (h.velocity_smooth.mono hA) hv
          (h.pressure_smooth.mono hA) hq h.support_compact
        · intro t ht
          exact h.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩
        · exact hev
        · intro t ht x
          exact h.divergence_free t ⟨ht.1.le, ht.2.trans hT⟩ x
        · exact hdv
        · intro t ht x
          exact (h.navier_stokes t ⟨ht.1, ht.2.trans hT⟩ x).trans (hC t ht x).symm
        · intro x
          exact (h.zero_initial_velocity x).trans (hB x).symm
      · intro t ht x
        rw [(le_antisymm (ht.2.trans (le_of_not_gt hT0)) ht.1 : t = 0), h.zero_initial_velocity, hB]) h ht.2 (v.velocity_smooth.mono hA)
    (v.pressure_smooth.mono hA) (v.energy_bounded.mono (show Icc (0 : ℝ) t ⊆ Ici 0 from fun _ hs => hs.1))
    (fun s hs => v.divergence_free s hs.1.le)
    (fun s hs => v.navier_stokes s hs.1)
    v.zero_initial_velocity t ⟨ht.1, le_rfl⟩

end NavierStokesR3.WholeSpaceUniqueness
