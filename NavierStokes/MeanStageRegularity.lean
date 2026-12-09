module

public import NavierStokes.MeanStateRegularity
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Primitive regularity under the actual mean stages

The temporal and rank increments below are the literal variable-gauge
stream constructions.  Their smoothness, moving support, and periodicity
are derived before updating the state.  No new residual regularity or
quantitative estimate is an input to preservation.
-/

namespace NavierStokes.MeanStageRegularity

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open MeanIncrementBounds CorrectionState LocalSignedRequest MeanStateRegularity

abbrev Plane := PressureStream.Plane
abbrev Point := PressureStream.Lift Plane
abbrev Scalar := MeanIncrementBounds.Field Point

namespace MovingField

variable {coord a b : ℝ} {U : SlowRegion coord} {f : Scalar}

theorem temporalAtIndex (hf : GaugeMomentBalances.MovingField U a b f)
    h (index : ℕ → ℕ) :
    GaugeMomentBalances.MovingField U a b
      (fun n => MeanChartCompatibility.temporalAtIndex h n (index n) (f n)) :=
  ⟨fun n => VariableGaugeMean.temporalAtIndex_contDiffOn h n (index n) U.isOpen
    (hf.smooth n) (hf.periodic n),
    fun n => VariableGaugeMean.temporalAtIndex_supportedGauge h n (index n) (hf.supported n),
    fun n R s _ => MeanChartCompatibility.temporalAtIndex_periodic h n (index n) (f n) R s⟩

theorem streamPotential (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b) {d} (hd : 0 < d) (M : ℕ → ℝ) (v : Plane) :
    GaugeMomentBalances.MovingField U a b
      (fun n => VariableGaugeMean.streamPotential d a b (M n)
        (VariableGaugeMean.qLength coord) v (f n)) :=
  ⟨fun n => VariableGaugeMean.streamPotential_q_contDiffOn U ha hab hd (M n) v
    (hf.smooth n) (hf.supported n),
    fun n => VariableGaugeMean.streamPotential_supportedGauge ha hab hd
      (VariableGaugeMean.qLength coord) v U.isOpen
      (fun s hs => VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos s hs))
      (hf.smooth n) (hf.supported n),
    fun n => VariableGaugeMean.streamPotential_periodicOn d a b (M n)
      (VariableGaugeMean.qLength coord) v (hf.periodic n)⟩

theorem divideRadius (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b) :
    GaugeMomentBalances.MovingField U a b (fun n => PressureStream.divideRadius (f n)) := by
  have he := MovingField.coefficient_mul hf ha hab (fun _ => contDiffOn_fst.inv (fun _ hx => hx.1.ne') : SmoothOn (LocalRankDefect.positiveDomain U.carrier)
      (fun (_ : ℕ) x => x.1⁻¹)) (fun _ _ _ _ _ _ _ => rfl : PositivePeriodic U.carrier (fun (_ : ℕ) x => x.1⁻¹))
  simp [mul_comm] at he ⊢
  exact he

theorem streamBeta (hf : GaugeMomentBalances.MovingField U a b f)
    (ε : ℕ → ℝ) (w : Plane × Plane) :
    GaugeMomentBalances.MovingField U a b (fun n => PressureStream.streamBeta (ε n • w) (f n)) := by
  simpa [LocalRankDefect.streamBeta_smul, PressureStream.streamBeta,
    PressureStream.graphDz, Pi.neg_apply] using (MovingField.band_mul
        (MovingField.neg (MovingField.directional hf (0, w))) ε)

theorem streamGamma (hf : GaugeMomentBalances.MovingField U a b f)
    (ha : 0 < a) (hab : a < b) d (M : ℕ → ℝ) (v : Plane) :
    GaugeMomentBalances.MovingField U a b
      (fun n => PressureStream.streamGamma (PressureStream.physicalSpeed d (M n))
        ((0 : Plane), v) (f n)) := by
  convert! MovingField.add (MovingField.add (MovingField.directional hf (1, 0)) (MovingField.coefficient_mul
      (MovingField.directional hf (0, (0, v))) ha hab (show SmoothOn (LocalRankDefect.positiveDomain U.carrier)
        (fun n x => PressureStream.physicalSpeed d (M n) x.1) by
          intro n x hx
          exact ((PressureStream.physicalSpeed_smooth d (M n) hx.1.ne').comp x
            contDiffAt_fst).contDiffWithinAt) (fun _ _ _ _ _ _ _ => rfl : PositivePeriodic U.carrier
        (fun n x => PressureStream.physicalSpeed d (M n) x.1)))) (divideRadius hf ha hab) using 1
  funext n x
  exact congrArg (· + PressureStream.divideRadius (f n) x) ((fun (d M : ℝ) v F x ↦ show PressureStream.graphDr (PressureStream.physicalSpeed d M) ((0 : Plane), v) F x =
        fderiv ℝ F x (1, 0) + PressureStream.physicalSpeed d M x.1 *
          fderiv ℝ F x (0, (0, v)) by
      change fderiv ℝ F x (1, _ • ((0 : Plane), v)) = _
      rw [show (((1 : ℝ), PressureStream.physicalSpeed d M x.1 • ((0 : Plane), v)) : Point) =
          (1, (0, (0 : Plane))) + PressureStream.physicalSpeed d M x.1 • (0, (0, v)) by simp]
      simp only [map_add, map_smul]
      rfl) d (M n) v (f n) x)

end MovingField

section Temporal

variable {coord : ℝ} {U : SlowRegion coord} {g : VariableGaugeMean.GaugeData Plane}
    {c : Context Point} {u : State Point}

/-- Actual stream-based temporal coefficients, including the radial
component and all radii. -/
theorem temporalIncrement_moving (H : PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    h index (axial : Plane × Plane) :
    MovingTriple U g.radial.inner g.radial.outer
      (VariableGaugeMean.temporalIncrementState g h index axial c u) := by
  have hp : GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.temporalPotential g h index c u) := by
    convert! MovingField.streamPotential (MovingField.temporalAtIndex (H.axial_reconstructed ha hd hell hfixed) h index) ha g.radial.inner_lt_outer hd
      g.radial.frequency g.radial.radialDirection using 1
    funext n x
    simp [VariableGaugeMean.temporalPotential, hell]
  exact ⟨MovingField.streamBeta hp c.operators.epsilon axial, (MovingField.temporalAtIndex (H.theta ha g.radial.inner_lt_outer) h index),
    MovingField.streamGamma hp ha g.radial.inner_lt_outer
      g.radial.exponent g.radial.frequency g.radial.radialDirection⟩

theorem temporalStage_primitive (H : PrimitiveData U g.radial.inner g.radial.outer c u)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord)
    (hfixed : (VariableGaugeMean.reconstructState g c u).pressure = u.pressure)
    h index (axial : Plane × Plane) :
    PrimitiveData U g.radial.inner g.radial.outer c
      (VariableGaugeMean.temporalStageState g h index axial c u) := by
  refine ⟨H.operators, H.base, H.mean.updated (temporalIncrement_moving H ha hd hell hfixed h index axial), ?_, H.virtualTheta, H.virtualAxial⟩
  intro i j
  rw [GaugeDebtIncrement.temporalStage_covariance]
  exact H.covariance i j

end Temporal

/-! ## The measured debt remains an actual smooth input to rank repair -/

theorem debt_smooth {coord a b} {U : SlowRegion coord} {c : Context Point} {u : State Point}
    (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b) n :
    ContDiffOn ℝ ∞ (debt c u n) U.carrier := by
  apply contDiffOn_pi.2
  intro i
  fin_cases i
  · simp [debt]
    exact ((H.source ha hab).radialMoment_smooth ha hab 0 n)
  · simp [debt]
    exact ((H.angular_flux ha hab).axial.radialMoment_smooth ha hab 2 n)
  · simp [debt, axialDefect, Pi.sub_apply, Pi.smul_apply]
    exact ((H.axial_flux ha hab).axial.radialMoment_smooth ha hab 1 n).sub (contDiffOn_const.mul ((H.source ha hab).radialMoment_smooth ha hab 2 n))

/-- The fixed rank geometry can be reused at a new state.  Its only
state-dependent analytic field, smoothness of the measured debt, is
reproved from that state's primitive invariant. -/
theorem rankGeometry_for_state {coord a b} {U : SlowRegion coord}
    {g} {r : RankData Plane}
    {c : Context Point} {u v : State Point}
    (H : PrimitiveData U a b c u) (ha : 0 < a) (hab : a < b)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c v) :
    LocalRankDefect.RankGeometry g r U.carrier c u :=
  { primitive_inner_pos := hg.primitive_inner_pos
    exponent_pos := hg.exponent_pos
    lambda_pos := hg.lambda_pos
    inner_pos := hg.inner_pos
    inner_lt_outer := hg.inner_lt_outer
    coefficient_ne := hg.coefficient_ne
    length_pos := hg.length_pos
    velocity_ne := hg.velocity_ne
    coefficient_smooth := hg.coefficient_smooth
    length_smooth := hg.length_smooth
    velocity_smooth := hg.velocity_smooth
    debt_smooth := debt_smooth H ha hab
    gauge_length_pos := hg.gauge_length_pos
    gauge_left := hg.gauge_left
    gauge_right := hg.gauge_right
    angular_model := hg.angular_model
    axial_model := hg.axial_model }

section Rank

variable {coord : ℝ} {U : SlowRegion coord} {g : VariableGaugeMean.GaugeData Plane}
    {r : RankData Plane} {c : Context Point} {u : State Point}

/-- The actual desired rank source has support inside the original
moving gauge, using its proved reserved-patch support and enclosure. -/
theorem rankDesired_moving (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord) :
    GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (fun n => MeanRankUpdate.slowLift (rankDesiredAxial r c u n)) := by
  refine ⟨hg.desired_lift_smooth, ?_, fun _ _ _ _ _ _ => rfl⟩
  intro n x hx hn
  have hs := hg.desired_supportedGauge n x hx hn
  have hl := hg.gauge_left n x.2.1 hx
  have hr := hg.gauge_right n x.2.1 hx
  rw [hell n] at hl hr
  exact ⟨hl.trans hs.1, hs.2.trans hr⟩

theorem rankIncrement_moving (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord) (axial : Plane × Plane) :
    MovingTriple U g.radial.inner g.radial.outer
      (VariableGaugeMean.rankIncrementState g r axial c u) := by
  have hp : GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
      (VariableGaugeMean.rankPotential g r c u) := by
    convert! MovingField.streamPotential (rankDesired_moving hg hell) hg.primitive_inner_pos g.radial.inner_lt_outer
      hg.exponent_pos g.radial.frequency g.radial.radialDirection using 1
    funext n x
    simp [VariableGaugeMean.rankPotential, hell]
  exact ⟨MovingField.streamBeta hp c.operators.epsilon axial, (show GaugeMomentBalances.MovingField U g.radial.inner g.radial.outer
   (VariableGaugeMean.rankIncrementState g r axial c u).angular by
      refine ⟨hg.angular_lift_smooth, ?_, fun _ _ _ _ _ _ => rfl⟩
      intro n x hx hn
      have hs := hg.angular_supportedGauge axial n x hx hn
      have hl := hg.gauge_left n x.2.1 hx
      have hr := hg.gauge_right n x.2.1 hx
      rw [hell n] at hl hr
      exact ⟨hl.trans hs.1, hs.2.trans hr⟩),
    MovingField.streamGamma hp hg.primitive_inner_pos g.radial.inner_lt_outer
      g.radial.exponent g.radial.frequency g.radial.radialDirection⟩

theorem rankStage_primitive (H : PrimitiveData U g.radial.inner g.radial.outer c u)
    (hg : LocalRankDefect.RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = VariableGaugeMean.qLength coord) (axial : Plane × Plane) :
    PrimitiveData U g.radial.inner g.radial.outer c
      (VariableGaugeMean.rankStageState g r axial c u) := by
  refine ⟨H.operators, H.base, H.mean.updated (rankIncrement_moving hg hell axial), ?_, H.virtualTheta, H.virtualAxial⟩
  intro i j
  rw [LocalRankDefect.rankStage_covariance]
  exact H.covariance i j

end Rank

end

end NavierStokes.MeanStageRegularity
