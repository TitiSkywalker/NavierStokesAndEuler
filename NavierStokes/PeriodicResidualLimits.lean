module

public import NavierStokes.JointResidualLimits
public import NavierStokes.CandidateFromLimits
public import NavierStokes.SpatialLocalization
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-!
# Actual residual limits after spatial localization and periodization

The inputs concern the original potential and pressure: smoothness in the
open past, actual local one-sided extensions off the origin, and joint
vanishing of the actual residual jets at the origin. The boundary tensors
of the periodized residual are constructed, including at every nonzero
lattice copy of the origin. No residual identity or residual limit after
periodization is assumed.
-/

noncomputable section

namespace NavierStokes.PeriodicResidualLimits

open ProblemStatement Set Filter
open scoped Topology ContDiff

/-- The residual after cutting the potential, including all cutoff terms. -/
noncomputable def cutResidual (A : VelocityField) (p : PressureField) : VelocityField :=
  fun z => navierStokesResidual (SpatialLocalization.cutVelocity A)
    (SpatialLocalization.cutPressure p) z.1 z.2

theorem cutResidual_smoothOn {A : VelocityField} {p : PressureField} {U : Set SpaceTime}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hp : ContDiffOn ℝ ∞ p U) :
    ContDiffOn ℝ ∞ (cutResidual A p) U := by
  have hAc : ContDiffOn ℝ ∞ (SpatialLocalization.cutPotential A) U :=
    (SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul hA
  have huc : ContDiffOn ℝ ∞ (SpatialLocalization.cutVelocity A) U := by
    intro z hz
    exact (SpatialCurl.contDiffAt_spatialCurl
      (hAc.contDiffAt (hU.mem_nhds hz)) (by simp)).contDiffWithinAt
  exact ResidualRegularity.contDiffOn_residual hU huc
    ((SpatialLocalization.spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.mul hp)

theorem cutResidual_eventuallyEq {A B : VelocityField} {p q : PressureField}
    {z : SpaceTime} (hA : A =ᶠ[𝓝 z] B) (hp : p =ᶠ[𝓝 z] q) :
    cutResidual A p =ᶠ[𝓝 z] cutResidual B q := by
  have hAc : SpatialLocalization.cutPotential A =ᶠ[𝓝 z]
      SpatialLocalization.cutPotential B := by
    filter_upwards [hA] with w hw
    simp only [SpatialLocalization.cutPotential, hw]
  have hpc : SpatialLocalization.cutPressure p =ᶠ[𝓝 z]
      SpatialLocalization.cutPressure q := by
    filter_upwards [hp] with w hw
    simp only [SpatialLocalization.cutPressure, hw]
  exact ResidualRegularity.residual_eventuallyEq
    (SolenoidalDiagonal.spatialCurl_eventuallyEq hAc) hpc

/-- Cutoff and actual differentiation turn extensions of the two inputs
into a local extension of their full nonlinear residual. -/
noncomputable def cutResidualExtension {A : VelocityField} {p : PressureField} {x : Space}
    (eA : JointResidualLimits.OneSidedExtension A x)
    (ep : JointResidualLimits.OneSidedExtension p x) :
    JointResidualLimits.OneSidedExtension (cutResidual A p) x where
  value := cutResidual eA.value ep.value
  domain := eA.domain ∩ ep.domain
  isOpen := eA.isOpen.inter ep.isOpen
  mem := ⟨eA.mem, ep.mem⟩
  smooth := cutResidual_smoothOn (eA.isOpen.inter ep.isOpen)
    (eA.smooth.mono inter_subset_left) (ep.smooth.mono inter_subset_right)
  agrees := by
    intro z hz
    have hO := (eA.isOpen.inter ep.isOpen).inter (SpacetimeEndpoint.openPast_isOpen 1)
    apply (cutResidual_eventuallyEq (z := z) ?_ ?_).self_of_nhds
    · filter_upwards [hO.mem_nhds hz] with w hw
      exact eA.agrees ⟨hw.1.1, hw.2⟩
    · filter_upwards [hO.mem_nhds hz] with w hw
      exact ep.agrees ⟨hw.1.2, hw.2⟩

theorem cutResidual_awayExtensions {A : VelocityField} {p : PressureField}
    (hA : JointResidualLimits.AwayExtensions A)
    (hp : JointResidualLimits.AwayExtensions p) :
    JointResidualLimits.AwayExtensions (cutResidual A p) := by
  intro x hx
  exact ⟨cutResidualExtension (Classical.choice (hA x hx)) (Classical.choice (hp x hx))⟩

/-! ## Exact translation and disjoint-support identities -/

/-- A chosen fundamental-cube representative; its discontinuities will not
be assumed to preserve continuity of the constructed boundary tensors. -/
noncomputable def nearestIndex (x : Space) : Fin 3 → ℤ := fun i => round (x i)

noncomputable def representative (x : Space) : Space :=
  x - CompactForceDecay.integerShift (nearestIndex x)

theorem representative_mem_innerCube (x : Space) :
    representative x ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  have h := abs_sub_round (x i)
  change |(representative x) i| < 1 - 1 / 4
  simp only [representative, PiLp.sub_apply, CompactForceDecay.integerShift_apply, nearestIndex]
  linarith

@[simp] theorem representative_zero : representative (0 : Space) = 0 := by
  ext i
  simp [representative, nearestIndex, CompactForceDecay.integerShift_apply]

theorem spatial_sub_tendsto_past (a x : Space) :
    Tendsto (fun z : SpaceTime => (z.1, z.2 - a))
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝[SpacetimeEndpoint.openPast 1] (1, x - a)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨hz.1, mem_univ _⟩

/-! ## The constructed boundary series -/

noncomputable def boundaryLimits (A : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A)
    (ep : JointResidualLimits.AwayExtensions p) (x : Space) :
    FormalMultilinearSeries ℝ SpaceTime Space :=
  JointResidualLimits.boundaryLimits (cutResidual A p)
    (cutResidual_awayExtensions eA ep) (representative x)

@[simp] theorem boundaryLimits_zero (A : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A)
    (ep : JointResidualLimits.AwayExtensions p) (n : ℕ) :
    boundaryLimits A p eA ep 0 n = 0 := by
  simp only [boundaryLimits, representative_zero, JointResidualLimits.boundaryLimits_zero]

@[simp] theorem representative_integerShift (k : Fin 3 → ℤ) :
    representative (CompactForceDecay.integerShift k) = 0 := by
  ext i
  simp [representative, nearestIndex, CompactForceDecay.integerShift_apply]

theorem integerShift_eq_lattice (k : PeriodicLocalization.Lattice) :
    CompactForceDecay.integerShift k = PeriodicLocalization.lattice k := by
  ext i
  simp only [CompactForceDecay.integerShift_apply, PeriodicLocalization.lattice_apply]

/-- Every lattice copy of the distinguished origin has the same zero jets. -/
@[simp] theorem boundaryLimits_lattice (A : VelocityField) (p : PressureField)
    (eA : JointResidualLimits.AwayExtensions A)
    (ep : JointResidualLimits.AwayExtensions p) (k : PeriodicLocalization.Lattice) (n : ℕ) :
    boundaryLimits A p eA ep (PeriodicLocalization.lattice k) n = 0 := by
  rw [← integerShift_eq_lattice]
  simp only [boundaryLimits, representative_integerShift, JointResidualLimits.boundaryLimits_zero]

/-! ## Direct candidate bridge with only original local analytic inputs -/

end NavierStokes.PeriodicResidualLimits
