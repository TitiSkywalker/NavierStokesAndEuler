module

public import NavierStokes.GaugeAliasDecay
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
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

@[expose] public section

/-!
# Local mass preservation for the actual moving-gauge temporal update

All conclusions are restricted to the valid open slow region. The common
torus index and the moving radial support are retained throughout.
-/

noncomputable section

namespace NavierStokes.GaugeMassPreservation

open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval BigOperators
open VariableGaugeMean LocalSignedRequest CorrectionState

abbrev Plane := PressureStream.Plane
abbrev Point := PressureStream.Lift Plane

/-- Equality of the moving and frozen stream realizations on one complete
radial/torus fiber. Radial differentiation, including at zero, is retained. -/
theorem streamGamma_frozen_on {coord a b d M} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (v : Plane)
    {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f)
    {s : Plane} (hsm : s ∈ U.carrier) R Y :
    PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : Plane), v)
      (streamPotential d a b M (qLength coord) v f) (R, (s, Y)) =
    PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : Plane), v)
      (PressureStream.streamPotential d (qLength coord s * a) (qLength coord s * b)
        M ((0 : Plane), v) (PhysicalMeanDomain.freezeSlow s f)) (R, (s, Y)) := by
  let F := PhysicalMeanDomain.freezeSlow s f
  have hl := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hsm)
  have he (r : ℝ) (Z : Plane) : streamPotential d a b M (qLength coord) v f (r, (s, Z)) =
      PressureStream.streamPotential d (qLength coord s * a) (qLength coord s * b)
        M ((0 : Plane), v) F (r, (s, Z)) := (streamPotential_eq_fixed d a b M (qLength coord) v f (r, (s, Z))).trans
      (PhysicalMeanDomain.streamPotential_fiberLocal d (qLength coord s * a) (qLength coord s * b)
        M v f F s (fun _ _ => rfl) r Z)
  change PressureStream.graphDr _ _ _ _ + _ = PressureStream.graphDr _ _ _ _ + _
  rw [graphDr_eq_on_radialFiber (((streamPotential_q_contDiffOn U ha hab hd M v hf hs).contDiffAt
      ((PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hsm)).differentiableAt (by simp) : DifferentiableAt ℝ (streamPotential d a b M (qLength coord) v f) (R, (s, Y))) (((PressureStream.streamPotential_contDiff (mul_pos hl ha)
      (mul_lt_mul_of_pos_left hab hl) hd ((0 : Plane), v) (freezeSlow_contDiff U.isOpen hsm hf : ContDiff ℝ ∞ F) (show RadialAlias.RadiallySupported (qLength coord s * a) (qLength coord s * b) F by
          intro z hz
          exact hs (z.1, (s, z.2.2)) hsm hz)).differentiable (by simp)) _ : DifferentiableAt ℝ
      (PressureStream.streamPotential d (qLength coord s * a) (qLength coord s * b)
        M ((0 : Plane), v) F) (R, (s, Y))) he]
  exact congrArg (fun x => PressureStream.graphDr (PressureStream.physicalSpeed d M)
    ((0 : Plane), v) (PressureStream.streamPotential d (qLength coord s * a)
      (qLength coord s * b) M ((0 : Plane), v) F) (R, (s, Y)) + x / R) (he R Y)

theorem continuous_torus_slice {U} {f : Point → ℝ}
    (hf : ContinuousOn f (PhysicalMeanDomain.slowDomain U)) {s} (hs : s ∈ U) R :
    Continuous (fun Y : Plane => f (R, (s, Y))) :=
  hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => hs)

theorem torusAverage_add_slice (f g : Point → ℝ) R s
    (hf : Continuous (fun Y => f (R, (s, Y)))) (hg : Continuous (fun Y => g (R, (s, Y)))) :
    PressureStream.torusAverage (fun z => f z + g z) (R, s) =
      PressureStream.torusAverage f (R, s) + PressureStream.torusAverage g (R, s) :=
  FourierAlias.torusMean_add hf hg

theorem radialMoment_congr_torusAverage k (f g : ScalarField Point)
    n s
    (he : ∀ R, PressureStream.torusAverage (f n) (R, s) =
      PressureStream.torusAverage (g n) (R, s)) :
    radialMoment k f n s = radialMoment k g n s := by
  rw [StateMomentBalances.state_radialMoment_eq, StateMomentBalances.state_radialMoment_eq]
  apply integral_congr_ae
  filter_upwards [] with R
  exact congrArg (R ^ k * ·) (he R)

/-- The two conserved mean masses, restricted to a specified slow set. -/
noncomputable def ZeroMassesOn (U : Set Plane) (u : State Point) : Prop :=
  ∀ n s, s ∈ U → radialMoment 2 u.mean.angular n s = 0 ∧
    radialMoment 1 u.mean.axial n s = 0

section Temporal

variable {coord : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = qLength coord)
    (h : ℝ) (index : ℕ → ℕ) (axial : Plane × Plane)
    (c : Context Point) (u : State Point)

include ha hd hell

theorem temporalIncrement_torusMean_on
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    n R {s : Plane} (hs : s ∈ U.carrier) :
    PressureStream.torusAverage ((temporalIncrementState g h index axial c u).angular n) (R, s) = 0 ∧
      PressureStream.torusAverage ((temporalIncrementState g h index axial c u).axial n) (R, s) = 0 := by
  constructor
  · exact GaugeAliasDecay.temporalAtIndex_zeroMean_on U h n (index n) (hθ n) (hpθ n) R hs
  · change PressureStream.torusAverage (PressureStream.streamGamma
      (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n)) ((0 : Plane), g.radial.radialDirection)
      (streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        (g.length n) g.radial.radialDirection
        (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n)))) (R, s) = 0
    rw [hell n]
    have hsm := temporalAtIndex_contDiffOn h n (index n) U.isOpen (hz n) (hpz n)
    have hm : (∫ r, r * PressureStream.torusAverage
        (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n)) (r, s)) = 0 := by
      simp_rw [GaugeAliasDecay.temporalAtIndex_zeroMean_on U h n (index n) (hz n) (hpz n) _ hs,
        mul_zero, integral_zero]
    rw [(fun {coord a b d M : ℝ} (U : SlowRegion coord)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
      {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
      (hs : SupportedGauge a b (qLength coord) U.carrier f)
      (hp : PhysicalMeanDomain.PeriodicOn U.carrier f)
      {s : Plane} (hsm : s ∈ U.carrier)
      (hm : (∫ r, r * PressureStream.torusAverage f (r, s)) = 0) R ↦ show PressureStream.torusAverage (PressureStream.streamGamma (PressureStream.physicalSpeed d M)
        ((0 : Plane), v) (streamPotential d a b M (qLength coord) v f)) (R, s) =
        PressureStream.torusAverage f (R, s) by
        let F := PhysicalMeanDomain.freezeSlow s f
        have hF : ContDiff ℝ ∞ F := freezeSlow_contDiff U.isOpen hsm hf
        have hFs : RadialAlias.RadiallySupported (qLength coord s * a) (qLength coord s * b) F := by
          intro z hz
          exact hs (z.1, (s, z.2.2)) hsm hz
        have hl := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hsm)
        calc
          _ = PressureStream.torusAverage (PressureStream.streamGamma (PressureStream.physicalSpeed d M)
              ((0 : Plane), v) (PressureStream.streamPotential d (qLength coord s * a)
                (qLength coord s * b) M ((0 : Plane), v) F)) (R, s) :=
            PressureStream.torusAverage_congr_slice (R, s) (streamGamma_frozen_on U ha hab hd v hf hs hsm R)
          _ = PressureStream.torusAverage F (R, s) :=
            PressureStream.streamGamma_bar_eq_desired (mul_pos hl ha)
              (mul_lt_mul_of_pos_left hab hl) hd v hF hFs (fun r t Y k => hp r s hsm Y k : PressureStream.TorusPeriodicLift F) (fun t ↦ (hm : (∫ r, r * PressureStream.torusAverage F (r, t)) = 0)) (R, s)
          _ = _ := rfl) U ha g.radial.inner_lt_outer hd g.radial.radialDirection hsm (temporalAtIndex_supportedGauge h n (index n) (hsz n)) (fun r t _ Y k => MeanChartCompatibility.temporalAtIndex_periodic h n (index n) (u.axialResidual c n) r t Y k : PhysicalMeanDomain.PeriodicOn U.carrier
        (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n))) hs hm R]
    exact GaugeAliasDecay.temporalAtIndex_zeroMean_on U h n (index n) (hz n) (hpz n) R hs

theorem temporalIncrement_slice_continuous_on
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    n R {s : Plane} (hs : s ∈ U.carrier) :
    Continuous (fun Y => (temporalIncrementState g h index axial c u).angular n (R, (s, Y))) ∧
      Continuous (fun Y => (temporalIncrementState g h index axial c u).axial n (R, (s, Y))) := by
  constructor
  · exact continuous_torus_slice
      (temporalAtIndex_contDiffOn h n (index n) U.isOpen (hθ n) (hpθ n)).continuousOn hs R
  · change Continuous (fun Y => PressureStream.streamGamma
      (PressureStream.physicalSpeed g.radial.exponent (g.radial.frequency n)) ((0 : Plane), g.radial.radialDirection)
      (streamPotential g.radial.exponent g.radial.inner g.radial.outer (g.radial.frequency n)
        (g.length n) g.radial.radialDirection
        (MeanChartCompatibility.temporalAtIndex h n (index n) (u.axialResidual c n))) (R, (s, Y)))
    rw [hell n]
    exact (fun {coord a b d M : ℝ} (U : SlowRegion coord)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d) v
      {f : Point → ℝ} (hf : ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier))
      (hs : SupportedGauge a b (qLength coord) U.carrier f)
      {s : Plane} (hsm : s ∈ U.carrier) R ↦ show Continuous (fun Y => PressureStream.streamGamma (PressureStream.physicalSpeed d M) ((0 : Plane), v)
        (streamPotential d a b M (qLength coord) v f) (R, (s, Y))) by
        let F := PhysicalMeanDomain.freezeSlow s f
        have hl := qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hsm)
        exact ((PressureStream.streamGamma_contDiff (M := M) (mul_pos hl ha)
            (mul_lt_mul_of_pos_left hab hl) hd ((0 : Plane), v) (freezeSlow_contDiff U.isOpen hsm hf : ContDiff ℝ ∞ F) (show RadialAlias.RadiallySupported (qLength coord s * a) (qLength coord s * b) F by
                intro z hz
                exact hs (z.1, (s, z.2.2)) hsm hz)).continuous.comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id)) : Continuous (fun Y => PressureStream.streamGamma
            (PressureStream.physicalSpeed d M) ((0 : Plane), v)
            (PressureStream.streamPotential d (qLength coord s * a) (qLength coord s * b)
              M ((0 : Plane), v) F) (R, (s, Y)))).congr (fun Y => (streamGamma_frozen_on U ha hab hd v hf hs hsm R Y).symm)) U ha g.radial.inner_lt_outer hd g.radial.radialDirection
      (temporalAtIndex_contDiffOn h n (index n) U.isOpen (hz n) (hpz n))
      (temporalAtIndex_supportedGauge h n (index n) (hsz n)) hs R

/-- Pressure reconstruction and the stored temporal alias leave the actual
angular/axial torus means unchanged after the common-index increment. -/
theorem temporalStage_torusMean_on
    (hmθ : ∀ n, ContinuousOn (u.mean.angular n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hmz : ∀ n, ContinuousOn (u.mean.axial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    n R {s : Plane} (hs : s ∈ U.carrier) :
    PressureStream.torusAverage ((temporalStageState g h index axial c u).mean.angular n) (R, s) =
        PressureStream.torusAverage (u.mean.angular n) (R, s) ∧
      PressureStream.torusAverage ((temporalStageState g h index axial c u).mean.axial n) (R, s) =
        PressureStream.torusAverage (u.mean.axial n) (R, s) := by
  have hz0 := temporalIncrement_torusMean_on U g ha hd hell h index axial c u hθ hz hpθ hpz hsz n R hs
  have hA := temporalIncrement_slice_continuous_on U g ha hd hell h index axial c u hθ hz hpθ hpz hsz n R hs
  constructor
  · change PressureStream.torusAverage (fun z => u.mean.angular n z +
      (temporalIncrementState g h index axial c u).angular n z) (R, s) = _
    rw [torusAverage_add_slice _ _ R s (continuous_torus_slice (hmθ n) hs R) hA.1, hz0.1, add_zero]
  · change PressureStream.torusAverage (fun z => u.mean.axial n z +
      (temporalIncrementState g h index axial c u).axial n z) (R, s) = _
    rw [torusAverage_add_slice _ _ R s (continuous_torus_slice (hmz n) hs R) hA.2, hz0.2, add_zero]

/-- The literal reconstructed temporal state preserves both physical mean
masses on the valid slow region. No statement is made outside that region. -/
theorem temporalStage_preserve_masses_on
    (hmθ : ∀ n, ContinuousOn (u.mean.angular n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hmz : ∀ n, ContinuousOn (u.mean.axial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    n {s : Plane} (hs : s ∈ U.carrier) :
    radialMoment 2 (temporalStageState g h index axial c u).mean.angular n s =
        radialMoment 2 u.mean.angular n s ∧
      radialMoment 1 (temporalStageState g h index axial c u).mean.axial n s =
        radialMoment 1 u.mean.axial n s := by
  constructor
  · grind [radialMoment_congr_torusAverage, temporalStage_torusMean_on]
  · exact radialMoment_congr_torusAverage 1 _ _ n s (fun R =>
      (temporalStage_torusMean_on U g ha hd hell h index axial c u
        hmθ hmz hθ hz hpθ hpz hsz n R hs).2)

theorem temporalStage_zeroMassesOn
    (hmθ : ∀ n, ContinuousOn (u.mean.angular n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hmz : ∀ n, ContinuousOn (u.mean.axial n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hθ : ∀ n, ContDiffOn ℝ ∞ (u.thetaResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hz : ∀ n, ContDiffOn ℝ ∞ (u.axialResidual c n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hpθ : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.thetaResidual c n))
    (hpz : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (u.axialResidual c n))
    (hsz : ∀ n, SupportedGauge g.radial.inner g.radial.outer (qLength coord) U.carrier (u.axialResidual c n))
    (hu : ZeroMassesOn U.carrier u) :
    ZeroMassesOn U.carrier (temporalStageState g h index axial c u) := by
  intro n s hs
  have he := temporalStage_preserve_masses_on U g ha hd hell h index axial c u
    hmθ hmz hθ hz hpθ hpz hsz n hs
  exact ⟨he.1.trans (hu n s hs).1, he.2.trans (hu n s hs).2⟩

end Temporal

end NavierStokes.GaugeMassPreservation
