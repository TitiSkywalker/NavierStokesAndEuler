module

public import NavierStokes.SpatialLocalization
public import NavierStokes.LocalRankDefect
public import NavierStokes.OffplaneCorrectionExtensions
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import Init.Tactics
public import NavierStokes.AxisymmetricResidual
public import NavierStokes.PhysicalWaveSum
public import NavierStokes.ResidualCalculus
public import NavierStokes.SolenoidalDiagonal
public import NavierStokes.VariableGaugeMean
open Real

@[expose] public section

/-!
# Direct angular means in the physical diagonal

The angular velocity is retained as a direct field. It is not replaced by
an axial primitive. Axisymmetry proves its divergence equation, and an
annular zero germ removes the coordinate singularity on the axis.
-/

noncomputable section

namespace NavierStokes.DirectAngularDiagonal

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

abbrev Slow := ℝ × ℝ
abbrev CylPoint := ℝ × (ℝ × ℝ)
abbrev Coefficient := CylPoint → ℝ

noncomputable def radius (w : SpaceTime) : ℝ :=
  PolarCharts.radius (PhysicalGraphBounds.radialProjection w)

noncomputable def slowPoint (w : SpaceTime) : Slow := (w.1, w.2 2)

noncomputable def cylPoint (w : SpaceTime) : CylPoint := (w.1, (radius w, w.2 2))

noncomputable def slowOfCyl (p : CylPoint) : Slow := (p.1, p.2.2)

noncomputable def physicalDomain (U : Set Slow) : Set SpaceTime := slowPoint ⁻¹' U

noncomputable def positiveDomain (U : Set Slow) : Set CylPoint :=
  {p | slowOfCyl p ∈ U ∧ 0 < p.2.1}

theorem slowPoint_smooth : ContDiff ℝ ∞ slowPoint :=
  contDiff_fst.prodMk ((AxisymmetricFields.projection 2).contDiff.comp contDiff_snd)

theorem physicalDomain_open {U} (hU : IsOpen U) : IsOpen (physicalDomain U) :=
  hU.preimage slowPoint_smooth.continuous

theorem positiveDomain_open {U} (hU : IsOpen U) : IsOpen (positiveDomain U) :=
  (hU.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
    (isOpen_lt continuous_const continuous_snd.fst)

theorem radius_nonneg w : 0 ≤ radius w := PolarCharts.radius_nonneg _

theorem radius_continuous : Continuous radius :=
  PolarCharts.radius_continuous.comp PhysicalGraphBounds.radialProjection.continuous

noncomputable def profileToCyl (p : AxisymmetricFields.ProfilePoint) : CylPoint :=
  (p.1, (sqrt (2 * p.2.1), p.2.2))

noncomputable def rate (b : Coefficient) (p : AxisymmetricFields.ProfilePoint) : ℝ :=
  b (profileToCyl p) / sqrt (2 * p.2.1)

/-- Literal angular velocity with physical tangential magnitude `b`. -/
noncomputable def angularField (b : Coefficient) (w : SpaceTime) : Space :=
  (-w.2 1 / radius w * b (cylPoint w)) • coordinateVector 0 +
    (w.2 0 / radius w * b (cylPoint w)) • coordinateVector 1

noncomputable def rotationField (F : AxisymmetricFields.Profile) (w : SpaceTime) : Space :=
  AxisymmetricResidual.pack (-w.2 1 * F (AxisymmetricFields.profilePoint w.1 w.2))
    (w.2 0 * F (AxisymmetricFields.profilePoint w.1 w.2)) 0

theorem profileToCyl_profilePoint w :
    profileToCyl (AxisymmetricFields.profilePoint w.1 w.2) = cylPoint w := by
  have he : 2 * AxisymmetricFields.radialEnergy w.2 = w.2 0 ^ 2 + w.2 1 ^ 2 := by
    unfold AxisymmetricFields.radialEnergy
    ring
  simp [profileToCyl, AxisymmetricFields.profilePoint, he, cylPoint, radius,
    PolarCharts.radius, PhysicalGraphBounds.radialProjection_apply]

theorem angularField_eq_rotationField b : angularField b = rotationField (rate b) := by
  funext w
  have hr : sqrt (2 * AxisymmetricFields.radialEnergy w.2) = radius w :=
    congrArg (fun p => p.2.1) (profileToCyl_profilePoint w)
  simp only [angularField, rotationField, rate]
  rw [profileToCyl_profilePoint]
  simp only [AxisymmetricFields.profilePoint, hr, AxisymmetricResidual.pack, zero_smul, add_zero]
  congr 1 <;> congr 1 <;> ring

theorem rate_smoothAt {U} (hU : IsOpen U) {b : Coefficient}
    (hb : ContDiffOn ℝ ∞ b (positiveDomain U)) {w}
    (hw : w ∈ physicalDomain U) (hr : 0 < radius w) :
    ContDiffAt ℝ ∞ (rate b) (AxisymmetricFields.profilePoint w.1 w.2) := by
  have hA : 0 < 2 * AxisymmetricFields.radialEnergy w.2 := by
    rw [(show 2 * AxisymmetricFields.radialEnergy w.2 = w.2 0 ^ 2 + w.2 1 ^ 2 by
        unfold AxisymmetricFields.radialEnergy
        ring)]
    exact sqrt_pos.1 hr
  have hs : ContDiffAt ℝ ∞ (fun p => sqrt (2 * p.2.1))
      (AxisymmetricFields.profilePoint w.1 w.2) :=
    (contDiffAt_const.mul contDiffAt_snd.fst).sqrt hA.ne'
  exact ((hb.contDiffAt ((positiveDomain_open hU).mem_nhds (show profileToCyl (AxisymmetricFields.profilePoint w.1 w.2) ∈ positiveDomain U by
      rw [profileToCyl_profilePoint]
      exact ⟨hw, hr⟩))).comp _ (contDiffAt_fst.prodMk (hs.prodMk contDiffAt_snd.snd))).div hs
    (sqrt_pos.2 hA).ne'

/-- A moving positive inner support radius is a primitive support datum.
It may shrink as the physical terminal point is approached. -/
structure AngularData (U : Set Slow) where
  scalar : Coefficient
  smooth : ContDiffOn ℝ ∞ scalar (positiveDomain U)
  inner : Slow → ℝ
  inner_continuous : ContinuousOn inner U
  inner_pos : ∀ s ∈ U, 0 < inner s
  vanishes : ∀ p, slowOfCyl p ∈ U → 0 ≤ p.2.1 → p.2.1 < inner (slowOfCyl p) → scalar p = 0

namespace AngularData

variable {U : Set Slow} (D : AngularData U)

theorem field_zero_germ (hU : IsOpen U) {w} (hw : w ∈ physicalDomain U)
    (hr : radius w < D.inner (slowPoint w)) :
    angularField D.scalar =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [(physicalDomain_open hU).mem_nhds hw, ((((D.inner_continuous.continuousAt (hU.mem_nhds hw)).comp slowPoint_smooth.continuous.continuousAt : ContinuousAt (fun y => D.inner (slowPoint y)) w).sub radius_continuous.continuousAt)
      (lt_mem_nhds (sub_pos.2 hr)))] with y hy hpy
  simp [angularField, (D.vanishes (cylPoint y) hy (radius_nonneg y) (sub_pos.1 hpy)), mul_zero, zero_smul, add_zero]

theorem field_smoothAt (hU : IsOpen U) {w} (hw : w ∈ physicalDomain U) :
    ContDiffAt ℝ ∞ (angularField D.scalar) w := by
  by_cases hr : 0 < radius w
  · rw [angularField_eq_rotationField]
    exact (fun {F : AxisymmetricFields.Profile} {w : SpaceTime}
      (hF : ContDiffAt ℝ ∞ F (AxisymmetricFields.profilePoint w.1 w.2)) ↦ show ContDiffAt ℝ ∞ (rotationField F) w by
        have hf := hF.comp w AxisymmetricFields.contDiff_profilePoint.contDiffAt
        exact (((((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd).contDiffAt.neg.mul hf).smul
          contDiffAt_const).add
          ((((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd).contDiffAt.mul hf).smul
            contDiffAt_const)).add (show ContDiffAt ℝ ∞ (fun _ => (0 : ℝ) • coordinateVector 2) w from contDiffAt_const)) (rate_smoothAt hU D.smooth hw hr)
  · have hz : radius w = 0 := le_antisymm (le_of_not_gt hr) (radius_nonneg w)
    exact contDiffAt_const.congr_of_eventuallyEq
      (D.field_zero_germ hU hw (hz ▸ D.inner_pos _ hw))

theorem field_smooth (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (angularField D.scalar) (physicalDomain U) :=
  fun _ hw => (D.field_smoothAt hU hw).contDiffWithinAt

theorem field_divergence (hU : IsOpen U) {w} (hw : w ∈ physicalDomain U) :
    spatialDivergence (angularField D.scalar) w.1 w.2 = 0 := by
  by_cases hr : 0 < radius w
  · rw [angularField_eq_rotationField]
    exact (fun {F : AxisymmetricFields.Profile} {w : SpaceTime}
      (hF : DifferentiableAt ℝ F (AxisymmetricFields.profilePoint w.1 w.2)) ↦ show spatialDivergence (rotationField F) w.1 w.2 = 0 by
        have hf := AxisymmetricFields.hasFDerivAt_profile_composition F w.1 w.2 hF
        unfold spatialDivergence spatialDerivative
        change (∑ i, fderiv ℝ (fun x => rotationField F (w.1, x)) w.2
          (coordinateVector i) i) = 0
        rw [show fderiv ℝ (fun x => rotationField F (w.1, x)) w.2 = _ from (AxisymmetricResidual.hasFDerivAt_pack
            ((AxisymmetricFields.projection 1).hasFDerivAt.neg.mul hf)
            ((AxisymmetricFields.projection 0).hasFDerivAt.mul hf)
            (hasFDerivAt_const (0 : ℝ) w.2)).fderiv,
          Fin.sum_univ_three]
        simp [AxisymmetricResidual.packDerivative_apply, AxisymmetricFields.profileDerivative_apply,
          coordinateVector]
        ring) ((rate_smoothAt hU D.smooth hw hr).differentiableAt (by simp))
  · have hz : radius w = 0 := le_antisymm (le_of_not_gt hr) (radius_nonneg w)
    have he' : (fun y => angularField D.scalar (w.1, y)) =ᶠ[𝓝 w.2] fun _ => 0 := ((D.field_zero_germ hU hw (hz ▸ D.inner_pos _ hw)).comp_tendsto
        (continuous_const.prodMk continuous_id).continuousAt)
    unfold spatialDivergence spatialDerivative
    rw [he'.fderiv_eq]
    simp

noncomputable def multiply (f : Coefficient) (hf : ContDiffOn ℝ ∞ f (positiveDomain U)) : AngularData U where
  scalar p := f p * D.scalar p
  smooth := hf.mul D.smooth
  inner := D.inner
  inner_continuous := D.inner_continuous
  inner_pos := D.inner_pos
  vanishes p hp hr hi := by rw [D.vanishes p hp hr hi, mul_zero]

end AngularData

theorem angularField_axis b t x (h0 : x 0 = 0) (h1 : x 1 = 0) :
    angularField b (t, x) = 0 := by
  simp [angularField, h0, h1]

theorem angularField_mul (f b : Coefficient) :
    angularField (fun p => f p * b p) = fun w => f (cylPoint w) • angularField b w := by grind [angularField, smul_add, smul_smul]

noncomputable def cutCoefficient (a : ℝ) (q b : Coefficient) : Coefficient :=
  fun p => SmoothCutoffs.scaledCutoff a (q p) * b p

noncomputable def AngularData.cut {U : Set Slow} (D : AngularData U) (a : ℝ)
    (q : Coefficient) (hq : ContDiffOn ℝ ∞ q (positiveDomain U)) : AngularData U :=
  D.multiply (fun p => SmoothCutoffs.scaledCutoff a (q p))
    ((SmoothCutoffs.scaledCutoff_contDiff a).comp_contDiffOn hq)

theorem divergence_cut_angular {U} (hU : IsOpen U) (D : AngularData U)
    a (q : Coefficient) (hq : ContDiffOn ℝ ∞ q (positiveDomain U))
    {w} (hw : w ∈ physicalDomain U) :
    spatialDivergence (fun y => SmoothCutoffs.scaledCutoff a (q (cylPoint y)) • angularField D.scalar y)
      w.1 w.2 = 0 := by
  rw [← (fun a (q b : Coefficient) ↦ (angularField_mul _ _ : angularField (cutCoefficient a q b) =
        fun w => SmoothCutoffs.scaledCutoff a (q (cylPoint w)) • angularField b w))]
  exact (D.cut a q hq).field_divergence hU hw

/-! ## Locally finite direct angular sums -/

noncomputable def angularSum (a : ℕ → ℝ) (q : SpaceTime → ℝ)
    (b : ℕ → Coefficient) : VelocityField :=
  SolenoidalDiagonal.potentialSum a q (fun j => angularField (b j))

noncomputable def angularPartial (a : ℕ → ℝ) (q : SpaceTime → ℝ)
    (b : ℕ → Coefficient) (N : ℕ) : VelocityField :=
  SolenoidalDiagonal.partialPotential a q (fun j => angularField (b j)) N

theorem divergence_congr {v w : VelocityField} {x} (h : v =ᶠ[𝓝 x] w) :
    spatialDivergence v x.1 x.2 = spatialDivergence w x.1 x.2 := by
  have he : (fun y => v (x.1, y)) =ᶠ[𝓝 x.2] fun y => w (x.1, y) :=
    h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  unfold spatialDivergence spatialDerivative
  rw [he.fderiv_eq]

theorem divergence_finset_sum {I : Type} J (v : I → VelocityField)
    (x : SpaceTime) (hv : ∀ j ∈ J, DifferentiableAt ℝ (fun y => v j (x.1, y)) x.2) :
    spatialDivergence (∑ j ∈ J, v j ·) x.1 x.2 =
      ∑ j ∈ J, spatialDivergence (v j) x.1 x.2 := by
  unfold spatialDivergence spatialDerivative
  rw [fderiv_fun_sum hv]
  simp only [_root_.sum_apply]
  calc
    _ = ∑ i, ∑ j ∈ J, (fderiv ℝ (fun y => v j (x.1, y)) x.2 (coordinateVector i)) i := by
      apply Finset.sum_congr rfl
      intro i _
      apply map_sum (EuclideanSpace.proj i) _ _
    _ = _ := Finset.sum_comm

theorem angularSum_axis a q b
    t x (h0 : x 0 = 0) (h1 : x 1 = 0) :
    angularSum a q b (t, x) = 0 := by
  simp [angularSum, SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage,
    angularField_axis _ _ _ h0 h1, smul_zero, tsum_zero]

/-! ## Curl potentials plus direct angular velocity -/

/-! ## The actual similarity cutoff -/

noncomputable def preterminalSlow : Set Slow := {s | s.1 < 1}

theorem preterminalSlow_open : IsOpen preterminalSlow := isOpen_lt continuous_fst continuous_const

noncomputable def qCoefficient (h : ℝ) : Coefficient := SimilarityProfile.q h

theorem qCoefficient_smooth {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (qCoefficient h) (positiveDomain preterminalSlow) :=
  fun _ hp => (SimilarityProfile.q_smoothAt hh hh1 hp.1).contDiffWithinAt

/-! ## The existing Cartesian spatial cutoff is axisymmetric -/

noncomputable def spatialProfile (p : CylPoint) : ℝ :=
  SpatialLocalization.cutoffProfile (p.2.1 ^ 2, p.2.2)

theorem spatialCut_angularSum_divergence {U} (hU : IsOpen U) (D : ℕ → AngularData U)
    {a} (ha : Tendsto a atTop atTop) (q : Coefficient)
    (hq : ContDiffOn ℝ ∞ q (positiveDomain U))
    (hqp : ContDiffOn ℝ ∞ (fun x => q (cylPoint x)) (physicalDomain U))
    (hpos : ∀ x ∈ physicalDomain U, 0 < q (cylPoint x))
    {x} (hx : x ∈ physicalDomain U) :
    spatialDivergence (SpatialLocalization.cutPotential
      (angularSum a (fun x => q (cylPoint x)) (fun j => (D j).scalar))) x.1 x.2 = 0 := by
  rw [(fun a q b ↦ show SpatialLocalization.cutPotential (angularSum a q b) =
        angularSum a q (fun j p => spatialProfile p * b j p) by
      rw [(fun a q (f : Coefficient)
          b ↦ show angularSum a q (fun j p => f p * b j p) = fun w => f (cylPoint w) • angularSum a q b w by
          funext w
          simp [angularSum, SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage, angularField_mul]
          simp_rw [smul_comm (SmoothCutoffs.scaledCutoff _ _) (f (cylPoint w))]
          exact tsum_const_smul'' _)]
      funext w
      rw [(fun w ↦ show spatialProfile (cylPoint w) = SpatialLocalization.spatialCutoff w.2 by
          have hr : radius w ^ 2 = w.2 0 ^ 2 + w.2 1 ^ 2 :=
            sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
          simp [spatialProfile, cylPoint, hr, SpatialLocalization.spatialCutoff,
            SpatialLocalization.radialSquare])]
      rfl)]
  exact (fun {U : Set Slow} hU (D : ℕ → AngularData U)
      {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) q
      (hq : ContDiffOn ℝ ∞ q (positiveDomain U))
      (hqp : ContDiffOn ℝ ∞ (fun x => q (cylPoint x)) (physicalDomain U))
      (hpos : ∀ x ∈ physicalDomain U, 0 < q (cylPoint x))
      {x : SpaceTime} (hx : x ∈ physicalDomain U) ↦ show spatialDivergence (angularSum a (fun x => q (cylPoint x)) (fun j => (D j).scalar)) x.1 x.2 = 0 by
      have hA := hqp.contDiffAt ((physicalDomain_open hU).mem_nhds hx)
      have angularSum_eventuallyEq_partial {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
          {q : SpaceTime → ℝ} {x : SpaceTime} (hq : ContinuousAt q x) (hx : 0 < q x)
          (b : ℕ → Coefficient) :
          ∃ N, angularSum a q b =ᶠ[𝓝 x] angularPartial a q b N := SolenoidalDiagonal.potentialSum_eventuallyEq_partial ha hq hx _
      obtain ⟨N, hN⟩ := angularSum_eventuallyEq_partial ha hA.continuousAt (hpos x hx)
        (fun j => (D j).scalar)
      rw [divergence_congr hN]
      have hs (j : ℕ) : DifferentiableAt ℝ
          (fun y => SolenoidalDiagonal.cutStage a (fun x => q (cylPoint x))
            (fun j => angularField (D j).scalar) j (x.1, y)) x.2 :=
        ((SolenoidalDiagonal.cutStage_contDiffAt hA
          (fun j => (D j).field_smoothAt hU hx) j).comp x.2
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      change spatialDivergence (fun y => ∑ j ∈ Finset.range N,
        SolenoidalDiagonal.cutStage a (fun x => q (cylPoint x)) (fun j => angularField (D j).scalar) j y) x.1 x.2 = 0
      rw [divergence_finset_sum _ _ x (fun j _ => hs j)]
      apply Finset.sum_eq_zero
      intro j _
      exact divergence_cut_angular hU (D j) (a j) q hq hx) hU
    (fun j => (D j).multiply spatialProfile (SpatialLocalization.cutoffProfile_contDiff.comp ((contDiff_snd.fst.pow 2).prodMk contDiff_snd.snd) : ContDiff ℝ ∞ spatialProfile).contDiffOn) ha q hq hqp hpos hx

/-! ## Actual full-fiber means restricted to a physical graph -/

/-! ## Agreement with the actual offplane continuation fields -/

/-! ## Mixed finite prefixes and preservation of every axis jet -/

end NavierStokes.DirectAngularDiagonal
