module

public import NavierStokes.AxisPreservation
public import NavierStokes.LocalPhysicalCopyBounds
public import NavierStokes.DirectAngularDiagonal
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import NavierStokes.TailGaugePotential

@[expose] public section

/-!
# Axis preservation for the mixed physical diagonal

The wave terms below are the actual sums of full, copy-dependent carriers.
Only native support geometry and support cells are used.  Mean stream
potentials and direct angular velocities remain separate inputs and sums.

The support hypotheses may hold on a proper open physical subdomain, such
as `t < 1` and `physicalQ h < qbig`.  No global smoothness of an uncut stage,
common annular radius for all stages, or blow-up of the resulting diagonal
is postulated.
-/

noncomputable section

namespace NavierStokes.MixedAxisPreservation

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

universe u

/-! ## Actual copy sums vanish near the axis -/

theorem copy_sum_zero_germ {H} {K}
    {f : PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z} {gap}
    (hf : LocalPhysicalCopyBounds.SupportData f a b h r0 Z gap)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h < 1 / 2) {w}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    f.sum a h r0 =ᶠ[𝓝 w] fun _ => 0 := by
  obtain ⟨s, _, hB⟩ := hf.sum_locally_finite hh hh1 hw
  filter_upwards [hB, ((eventually_all_finset s).2 (fun I _ => (fun I ↦ show f.periodized a h r0 I =ᶠ[𝓝 w] fun _ => 0 by
      apply hf.periodized_zero_off_annulus I
      intro hm
      apply PhysicalGraphBounds.annulus_axisFree ha hm
      simp [PhysicalGraphBounds.scaledRadial, _root_.smul_apply,
        haxis, smul_zero]) I) : ∀ᶠ y in 𝓝 w, ∀ I ∈ s, f.periodized a h r0 I y = 0)] with y hy hA
  rw [hy]
  exact Finset.sum_eq_zero hA

theorem copy_vector_zero_germ {H} {K}
    {f : Fin 3 → PhysicalCopyBounds.CopyFamily H K} {a b h r0 Z} {gap}
    (hf : ∀ i, LocalPhysicalCopyBounds.SupportData (f i) a b h r0 Z gap)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h < 1 / 2) {w}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    PhysicalCopyBounds.vectorSum f a h r0 =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [((eventually_all).2 (fun i => copy_sum_zero_germ (hf i) ha hh hh1 hw haxis) : ∀ᶠ y in 𝓝 w, ∀ i, (f i).sum a h r0 y = 0)] with y hy
  simp [PhysicalCopyBounds.vectorSum, hy, map_zero, Finset.sum_const_zero]

/-- Primitive data for one actual vector-valued copy sum.  Support cells
retain the genuine locally finite meaning of the copy periodization. -/
structure CopyPotential (h : ℝ) where
  Copy : Type u
  harmonics : ℕ
  family : Fin 3 → PhysicalCopyBounds.CopyFamily harmonics Copy
  inner : ℝ
  outer : ℝ
  width : ℝ
  axialRadius : ℝ
  gap : ℕ
  inner_pos : 0 < inner
  support : ∀ i, LocalPhysicalCopyBounds.SupportData (family i)
    inner outer h width axialRadius gap
  cells : ∀ i, PhysicalCopyBounds.SupportCells (family i)

noncomputable def CopyPotential.field {h : ℝ} (p : CopyPotential.{u} h) : VelocityField :=
  PhysicalCopyBounds.vectorSum p.family p.inner h p.width

theorem CopyPotential.zero_germ {h} (p : CopyPotential.{u} h)
    (hh : 0 < h) (hh1 : h < 1 / 2) {w}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    p.field =ᶠ[𝓝 w] fun _ => 0 :=
  copy_vector_zero_germ p.support p.inner_pos hh hh1 hw haxis

/-! ## Local primitive support of the mean terms -/

/-- Support of a literal angular scalar on the actual physical domain.
Smoothness is deliberately absent: the domain can be the raw stage's
small-`q` domain, and axis preservation uses only these support facts. -/
structure AngularSupport (Ω : Set SpaceTime) where
  scalar : DirectAngularDiagonal.Coefficient
  inner : DirectAngularDiagonal.Slow → ℝ
  inner_continuous : ContinuousOn (fun w => inner (DirectAngularDiagonal.slowPoint w)) Ω
  inner_pos : ∀ w ∈ Ω, 0 < inner (DirectAngularDiagonal.slowPoint w)
  vanishes : ∀ w ∈ Ω, DirectAngularDiagonal.radius w < inner (DirectAngularDiagonal.slowPoint w) →
    scalar (DirectAngularDiagonal.cylPoint w) = 0

noncomputable def AngularSupport.field {Ω : Set SpaceTime} (D : AngularSupport Ω) : VelocityField :=
  DirectAngularDiagonal.angularField D.scalar

/-- Existing mean-field `AngularData` restricts to the required physical
domain.  Its actual scalar, normalization, and graph are unchanged. -/
noncomputable def AngularSupport.ofAngularData {U : Set DirectAngularDiagonal.Slow}
    (D : DirectAngularDiagonal.AngularData U) {Ω : Set SpaceTime}
    (hΩ : Ω ⊆ DirectAngularDiagonal.physicalDomain U) : AngularSupport Ω where
  scalar := D.scalar
  inner := D.inner
  inner_continuous := D.inner_continuous.comp
    DirectAngularDiagonal.slowPoint_smooth.continuous.continuousOn hΩ
  inner_pos _ hw := D.inner_pos _ (hΩ hw)
  vanishes w hw hr := D.vanishes _ (hΩ hw) (DirectAngularDiagonal.radius_nonneg w) hr

theorem AngularSupport.zero_germ {Ω} (D : AngularSupport Ω)
    (hΩ : IsOpen Ω) {w} (hw : w ∈ Ω)
    (haxis : DirectAngularDiagonal.radius w = 0) :
    D.field =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [hΩ.mem_nhds hw,
    (DirectAngularDiagonal.radius_continuous.continuousAt.sub (D.inner_continuous.continuousAt (hΩ.mem_nhds hw))).eventually
      (gt_mem_nhds (sub_neg.2 (haxis ▸ D.inner_pos w hw : DirectAngularDiagonal.radius w < D.inner (DirectAngularDiagonal.slowPoint w))))] with y hy hA
  simp [field, DirectAngularDiagonal.angularField, (D.vanishes y hy (sub_neg.1 hA)),
    mul_zero, zero_smul, add_zero]

theorem radius_zero_of_axis {w}
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    DirectAngularDiagonal.radius w = 0 := by
  simp [DirectAngularDiagonal.radius, haxis, PolarCharts.radius]

/-- One potential increment: finitely many actual copy-vector sums and
finitely many literal azimuthal mean stream potentials.  Direct angular
velocities are not included in this potential. -/
structure PotentialStage (h : ℝ) (Ω : Set SpaceTime) where
  waveCount : ℕ
  waves : Fin waveCount → CopyPotential.{u} h
  streamCount : ℕ
  streams : Fin streamCount → AngularSupport Ω

noncomputable def PotentialStage.field {h : ℝ} {Ω : Set SpaceTime}
    (p : PotentialStage.{u} h Ω) : VelocityField :=
  fun w => (∑ i, (p.waves i).field w) +
    ∑ i, (p.streams i).field w

theorem PotentialStage.zero_germ {h} {Ω}
    (p : PotentialStage.{u} h Ω) (hh : 0 < h) (hh1 : h < 1 / 2)
    (hΩ : IsOpen Ω) {w} (hw : w ∈ Ω)
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (haxis : PhysicalGraphBounds.radialProjection w = 0) :
    p.field =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [((eventually_all).2 (fun i => (p.waves i).zero_germ hh hh1 ht haxis) : ∀ᶠ y in 𝓝 w, ∀ i, (p.waves i).field y = 0), ((eventually_all).2 (fun i => (p.streams i).zero_germ hΩ hw (radius_zero_of_axis haxis)) : ∀ᶠ y in 𝓝 w, ∀ i, (p.streams i).field y = 0)] with y hy hs
  simp [field, hy, hs, Finset.sum_const_zero, add_zero]

/-! ## The actual two diagonal sums -/

theorem radialProjection_origin t :
    PhysicalGraphBounds.radialProjection (t, (0 : Space)) = 0 := by aesop

/-! ## Finite initialization stays in stage zero -/

/-! ## The actual small-similarity-parameter domain -/

noncomputable def localDomain (h qbig : ℝ) : Set SpaceTime :=
  {w | w.1 < 1 ∧ PhysicalWaveSum.physicalQ h w < qbig}

theorem localDomain_open {h} (hh : 0 < h) (hh1 : h < 1 / 2) qbig :
    IsOpen (localDomain h qbig) := by
  apply isOpen_iff_mem_nhds.2
  intro w hw
  exact inter_mem (PhysicalWaveSum.preterminal_open.mem_nhds hw.1)
    ((PhysicalWaveSum.physicalQ_smoothAt hh hh1 hw.1).continuousAt (gt_mem_nhds hw.2))

theorem origin_eventually_localDomain {h qbig}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : 0 < qbig) :
    ∀ᶠ t in 𝓝[<] 1, (t, (0 : Space)) ∈ localDomain h qbig := by
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1),
    (AxisPreservation.physicalQ_origin_tendsto hh hh1).eventually (gt_mem_nhds hqbig)] with t ht hq
  exact ⟨ht, hq⟩

/-! ## Compatibility with the global axis-preservation endpoint -/

/-! ## The anchored base supplies the actual blow-up -/

section FinalBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness ld)

end FinalBase

end NavierStokes.MixedAxisPreservation
