module

public import NavierStokes.RankStateBounds
public import NavierStokes.BaseRankPatch
public import NavierStokes.TemporalStateCoherence
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import NavierStokes.GaugeStateCoherence
open Matrix

@[expose] public section

/-!
# Coherence of the actual five-row rank correction

The debt is recomputed from the complete incoming state.  Primitive chart
data and the shared normalized inverse are transported before applying the
actual variable-gauge stream and pressure constructors.
-/

noncomputable section

namespace NavierStokes.RankStateCoherence

open Set Function Filter
open scoped Topology ContDiff
open PhysicalResidualNaturality GaugeStateCoherence

variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The whole-fiber moment of a compatible field, using only local slow
regularity and the actual torus covering. -/
theorem sourceMoment_on {l a : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) k m
    {V} {U} (hU : IsOpen U) (hmap : MapsTo P V U)
    {f} {g}
    (he : ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) a f g)
    (hg : ContDiffOn ℝ ∞ g (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U g) {s} (hs : s ∈ V) :
    MeanChartCompatibility.sourceMoment m f s =
      (a/l^(m+1)) * MeanChartCompatibility.sourceMoment m g (P s) := by
  let G := PhysicalMeanDomain.freezeSlow (P s) g
  rw [(fun g 
   (he : ∀ R Y, f (R,(s,Y)) = g (R,(s,Y))) ↦ show MeanChartCompatibility.sourceMoment m f s = MeanChartCompatibility.sourceMoment m g s by
      exact PhysicalMeanDomain.liftedPressureMass_fiberLocal _ _ s
        (fun R Y => congrArg (R^m * ·) (he R Y)) 0 0) _ (show ∀ R Y, f (R,(s,Y)) =
      MeanChartCompatibility.coverPull l P.toContinuousLinearMap k a G (R,(s,Y)) by
            intro R Y
            rw [coverPull_eq l hl.ne' P k]
            exact he (R,(s,Y)) hs),
    MeanChartCompatibility.sourceMoment_coverPull hl P.toContinuousLinearMap k m a (VariableGaugeMean.freezeSlow_contDiff hU (hmap hs) hg : ContDiff ℝ ∞ G) (show PressureStream.TorusPeriodicLift G by
        intro R t Y j
        exact hp R (P s) (hmap hs) Y j)]
  rfl

/-- Reference fields needed for the actual three measured debts. -/
structure DebtRegular (U : Set T) (C : CorrectionState.Context (PressureStream.Lift T))
    (u : CorrectionState.State (PressureStream.Lift T)) (n : ℕ) : Prop where
  radial : ContDiffOn ℝ ∞ (u.gr C n) (PhysicalMeanDomain.slowDomain U)
  angular : ContDiffOn ℝ ∞
    ((MeanIncrementBounds.thetaAxial C.base u.mean + u.covariance 2 1) n)
    (PhysicalMeanDomain.slowDomain U)
  axial : ContDiffOn ℝ ∞
    ((MeanIncrementBounds.axialAxial C.base u.mean + u.covariance 2 2) n)
    (PhysicalMeanDomain.slowDomain U)
  radial_periodic : PhysicalMeanDomain.PeriodicOn U (u.gr C n)
  angular_periodic : PhysicalMeanDomain.PeriodicOn U
    ((MeanIncrementBounds.thetaAxial C.base u.mean + u.covariance 2 1) n)
  axial_periodic : PhysicalMeanDomain.PeriodicOn U
    ((MeanIncrementBounds.axialAxial C.base u.mean + u.covariance 2 2) n)

/-- All three debts are measured from the full base and state.  The powers
are pressure `c²`, angular `c²/l³`, and axial `c²/l²`. -/
theorem measured_debt_on {l c : ℝ} (hl : 0 < l) (P : S ≃L[ℝ] T) k
    {V} {U} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    {C}
    {Cr}
    {u}
    {ur} {n nr}
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
    (R : DebtRegular U Cr ur nr) {s} (hs : s ∈ V) :
    CorrectionState.debt C u n s =
      MeanRankUpdate.scaleDebt l⁻¹ c (CorrectionState.debt Cr ur nr (P s)) := by
  have hA := H.gr G (PhysicalMeanDomain.slowDomain_open hV) hl.ne'
  rw [MeanChartCompatibility.stateDebt_eq_sourceDebt,
    MeanChartCompatibility.stateDebt_eq_sourceDebt]
  ext i
  fin_cases i
  · simp [(sourceMoment_on hl P k 0 hU hmap hA R.radial R.radial_periodic hs), MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt, hl.ne', pow_two, sourceMoment_on, R.radial_periodic]
  · change MeanChartCompatibility.sourceMoment 2
      (MeanIncrementBounds.thetaAxial C.base u.mean n + u.covariance 2 1 n) s = _
    rw [(sourceMoment_on hl P k 2 hU hmap ((G.base.thetaAxial H.mean).add (H.covariance 2 1)) R.angular R.angular_periodic hs)]
    simp [MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt,
      div_eq_mul_inv, pow_two, mul_comm, mul_assoc]
  · change MeanChartCompatibility.sourceMoment 1
      (MeanIncrementBounds.axialAxial C.base u.mean n + u.covariance 2 2 n) s - (1/2:ℝ) *
      MeanChartCompatibility.sourceMoment 2 (u.gr C n) s = _
    rw [(sourceMoment_on hl P k 1 hU hmap ((G.base.axialAxial H.mean).add (H.covariance 2 2)) R.axial R.axial_periodic hs), (sourceMoment_on hl P k 2 hU hmap hA R.radial R.radial_periodic hs)]
    simp only [MeanRankUpdate.scaleDebt, MeanChartCompatibility.sourceDebt,
      cons_val_two, cons_val_zero,
      cons_val_zero', cons_val_succ', vecHead, vecTail,
      cons_val_succ, comp_def, Pi.add_apply]
    field_simp ; ring

/-- Primitive rank data use one dimensionless kernel.  No rank-output or
debt equality is a field of this structure. -/
structure RankOn (V : Set S) (P : S → T) (l c : ℝ)
    (r : CorrectionState.RankData S) (rr : CorrectionState.RankData T) (n nr : ℕ) : Prop where
  lambda : r.lambda = rr.lambda
  inner : r.inner = rr.inner
  outer : r.outer = rr.outer
  length : ∀ s ∈ V, r.length n s = l⁻¹ * rr.length nr (P s)
  velocity : ∀ s ∈ V, r.velocity n s = c * rr.velocity nr (P s)
  coefficient : ∀ s ∈ V, r.coefficient n s = rr.coefficient nr (P s)
  reference_length : ∀ s ∈ V, rr.length nr (P s) ≠ 0
  reference_velocity : ∀ s ∈ V, rr.velocity nr (P s) ≠ 0

theorem RankOn.angular {V} {P} {l c} (hl : l ≠ 0) (hc : c ≠ 0)
    {r} {rr} {n nr}
    (H : RankOn V P l c r rr n nr)
    {C}
    {Cr}
    {u}
    {ur : CorrectionState.State (PressureStream.Lift T)} {s : S} (hs : s ∈ V)
    (hd : CorrectionState.debt C u n s = MeanRankUpdate.scaleDebt l⁻¹ c (CorrectionState.debt Cr ur nr (P s)))
    R : CorrectionState.rankAngular r C u n (R,s) =
      c * CorrectionState.rankAngular rr Cr ur nr (l*R,P s) := by
  change MeanRankUpdate.angularIncrement r.lambda (r.coefficient n s) r.inner r.outer
    (r.length n s) (r.velocity n s) (CorrectionState.debt C u n s) R = _
  rw [H.lambda, H.inner, H.outer, H.length s hs, H.velocity s hs, H.coefficient s hs, hd]
  have he := MeanChartCompatibility.rankAngular_scale (inv_ne_zero hl) hc
    (H.reference_length s hs) (H.reference_velocity s hs) rr.lambda (rr.coefficient nr (P s))
    rr.inner rr.outer (CorrectionState.debt Cr ur nr (P s)) (l*R)
  simp [inv_mul_cancel_left₀ hl] at he
  exact he

theorem RankOn.desiredAxial {V} {P} {l c} (hl : l ≠ 0) (hc : c ≠ 0)
    {r} {rr} {n nr}
    (H : RankOn V P l c r rr n nr)
    {C}
    {Cr}
    {u}
    {ur : CorrectionState.State (PressureStream.Lift T)} {s : S} (hs : s ∈ V)
    (hd : CorrectionState.debt C u n s = MeanRankUpdate.scaleDebt l⁻¹ c (CorrectionState.debt Cr ur nr (P s)))
    R : CorrectionState.rankDesiredAxial r C u n (R,s) =
      c * CorrectionState.rankDesiredAxial rr Cr ur nr (l*R,P s) := by
  change MeanRankUpdate.desiredAxialIncrement r.lambda (r.coefficient n s) r.inner r.outer
    (r.length n s) (r.velocity n s) (CorrectionState.debt C u n s) R = _
  rw [H.lambda, H.inner, H.outer, H.length s hs, H.velocity s hs, H.coefficient s hs, hd]
  have he := MeanChartCompatibility.rankDesiredAxial_scale (inv_ne_zero hl) hc
    (H.reference_length s hs) (H.reference_velocity s hs) rr.lambda (rr.coefficient nr (P s))
    rr.inner rr.outer (CorrectionState.debt Cr ur nr (P s)) (l*R)
  simp [inv_mul_cancel_left₀ hl] at he
  exact he

section ActualStep

variable {l c : ℝ} (hl : 0 < l) (hc : c ≠ 0) (P : S ≃L[ℝ] T) (k : ℕ)
  {V : Set S} {U : Set T} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
  {C : CorrectionState.Context (PressureStream.Lift S)}
  {Cr : CorrectionState.Context (PressureStream.Lift T)}
  {u : CorrectionState.State (PressureStream.Lift S)}
  {ur : CorrectionState.State (PressureStream.Lift T)} {n nr : ℕ}
  (H : StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
  (G : ContextOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
  (R : DebtRegular U Cr ur nr)
  {r : CorrectionState.RankData S} {rr : CorrectionState.RankData T}
  (K : RankOn V P l c r rr n nr)

include hc hV hU hmap H G R K

theorem rankAngular_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (MeanRankUpdate.slowLift (CorrectionState.rankAngular r C u n))
      (MeanRankUpdate.slowLift (CorrectionState.rankAngular rr Cr ur nr)) := by
  intro z hz
  exact K.angular hl.ne' hc hz (measured_debt_on hl P k hV hU hmap H G R hz) z.1

theorem rankDesiredAxial_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial r C u n))
      (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial rr Cr ur nr)) := by
  intro z hz
  exact K.desiredAxial hl.ne' hc hz (measured_debt_on hl P k hV hU hmap H G R hz) z.1

variable {g : VariableGaugeMean.GaugeData S} {gr : VariableGaugeMean.GaugeData T}
  (J : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
  (F : LocalRankDefect.RankGeometry gr rr U Cr ur)

include J F

/-- Naturality of the literal moving-gauge rank potential.  Its source is
the already constructed five-row inverse of the measured debt. -/
theorem rankPotential_on :
    ScalarOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) (c/l)
      (VariableGaugeMean.rankPotential g r C u n) (VariableGaugeMean.rankPotential gr rr Cr ur nr) := by
  change ScalarOn _ _ _ (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
    (VariableGaugeMean.streamPotential _ _ _ _ _ _ _)
  rw [TemporalStateCoherence.streamPotential_congr_profile J.exponent J.inner J.outer
    (gr.radial.frequency nr) (gr.length nr) gr.radial.radialDirection]
  exact (TemporalStateCoherence.streamPotential_on hl P k (J.inner ▸ F.primitive_inner_pos : 0 < g.radial.inner) g.radial.inner_lt_outer (J.exponent ▸ F.exponent_pos : 0 < g.radial.exponent)
      g.radial.radialDirection gr.radial.radialDirection J.frequency (g.length n) (gr.length nr)
      hU hmap J.positive J.length (rankDesiredAxial_on hl hc P k hV hU hmap H G R K)
      (F.desired_lift_smooth nr) (show VariableGaugeMean.SupportedGauge g.radial.inner g.radial.outer (gr.length nr) U
        (MeanRankUpdate.slowLift (CorrectionState.rankDesiredAxial rr Cr ur nr)) by
          intro z hz hn
          simpa [J.inner, J.outer] using (F.desired_slice_support nr hz (F.gauge_left nr _ hz) (F.gauge_right nr _ hz) hn)))

/-- All three components are the actual stream reconstruction of the
rank correction.  No output-increment coherence is assumed. -/
theorem rankIncrementState_on (axial : S × PressureStream.Plane) (axialr : T × PressureStream.Plane)
    (ha : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (C.operators.epsilon n • axial) = l • (Cr.operators.epsilon nr • axialr)) :
    TripleOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c
      (VariableGaugeMean.rankIncrementState g r axial C u)
      (VariableGaugeMean.rankIncrementState gr rr axialr Cr ur) n nr := by
  have hA := rankPotential_on hl hc P k hV hU hmap H G R K J F
  refine ⟨(TemporalStateCoherence.streamBeta_on hl P k (C.operators.epsilon n • axial)
      (Cr.operators.epsilon nr • axialr) ha hV hA).reweight (div_mul_cancel₀ c hl.ne'), rankAngular_on hl hc P k hV hU hmap H G R K, ?_⟩
  simpa [VariableGaugeMean.rankIncrementState, J.exponent] using
    (TemporalStateCoherence.streamGamma_on hl P k g.radial.radialDirection
        gr.radial.radialDirection J.frequency hV hA).reweight (div_mul_cancel₀ c hl.ne')

end ActualStep

/-- The actual state before the rank step's pressure is reconstructed. -/
noncomputable def rankAddedState (g : VariableGaugeMean.GaugeData S) (r : CorrectionState.RankData S)
    (axial : S × PressureStream.Plane) (C : CorrectionState.Context (PressureStream.Lift S))
    (u : CorrectionState.State (PressureStream.Lift S)) : CorrectionState.State (PressureStream.Lift S) :=
  u.addIncrement (VariableGaugeMean.rankIncrementState g r axial C u) 0 0 0 CorrectionState.ExcludedErrors.zero

theorem add_mean_on {D E} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V} {e} {c l}
    {u} {ur} {n nr}
    (H : StateOn V e c l u ur n nr) {m : MeanIncrementBounds.Triple D} {mr : MeanIncrementBounds.Triple E}
    (hm : TripleOn V e c m mr n nr) :
    StateOn V e c l
      (u.addIncrement m 0 0 0 CorrectionState.ExcludedErrors.zero)
      (ur.addIncrement mr 0 0 0 CorrectionState.ExcludedErrors.zero) n nr := by
  refine ⟨H.mean.updated hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [CorrectionState.State.addIncrement, add_zero] using H.pressure
  · simpa [CorrectionState.State.addIncrement, add_zero] using H.oscillation
  · simpa [CorrectionState.State.addIncrement, add_zero] using H.oscillatoryPressure
  · simpa [CorrectionState.State.addIncrement, CorrectionState.ExcludedErrors.add,
      CorrectionState.ExcludedErrors.zero, add_zero] using H.baseError
  · simpa [CorrectionState.State.addIncrement, CorrectionState.ExcludedErrors.add,
      CorrectionState.ExcludedErrors.zero, add_zero] using H.gaussian
  · simpa [CorrectionState.State.addIncrement, CorrectionState.ExcludedErrors.add,
      CorrectionState.ExcludedErrors.zero, add_zero] using H.aliasError

/-- Coherence survives the complete rank step, including the pressure
recomputed from the new actual radial residual. -/
theorem rankStageState_on {l c : ℝ} (hl : 0 < l) (hc : c ≠ 0) (P : S ≃L[ℝ] T) k
    {V} {U} (hV : IsOpen V) (hU : IsOpen U) (hmap : MapsTo P V U)
    {C}
    {Cr}
    {u}
    {ur} {n nr}
    (H : StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l u ur n nr)
    (G : ContextOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l C Cr n nr)
    (R : DebtRegular U Cr ur nr)
    {r} {rr}
    (K : RankOn V P l c r rr n nr)
    {g} {gr}
    (J : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (F : LocalRankDefect.RankGeometry gr rr U Cr ur)
    (axial : S × PressureStream.Plane) (axialr : T × PressureStream.Plane)
    (ha : (P.toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (C.operators.epsilon n • axial) = l • (Cr.operators.epsilon nr • axialr))
    (hf : ContDiffOn ℝ ∞ ((rankAddedState gr rr axialr Cr ur).gr Cr nr) (PhysicalMeanDomain.slowDomain U))
    (hp : PhysicalMeanDomain.PeriodicOn U ((rankAddedState gr rr axialr Cr ur).gr Cr nr))
    (hs : VariableGaugeMean.SupportedGauge gr.radial.inner gr.radial.outer (gr.length nr) U
      ((rankAddedState gr rr axialr Cr ur).gr Cr nr)) :
    StateOn (PhysicalMeanDomain.slowDomain V) (GaugeStateCoherence.chartEquiv l hl.ne' P k) c l
      (VariableGaugeMean.rankStageState g r axial C u)
      (VariableGaugeMean.rankStageState gr rr axialr Cr ur) n nr := GaugeStateCoherence.reconstructState_on hl P k hV hU hmap g gr C Cr
    (rankAddedState g r axial C u) (rankAddedState gr rr axialr Cr ur) n nr
    (J.inner ▸ F.primitive_inner_pos) (J.exponent ▸ F.exponent_pos) J (add_mean_on H (rankIncrementState_on hl hc P k hV hU hmap H G R K J F axial axialr ha)) G hf hp hs

/-! ## The actual normalized data used by the recurrence -/

theorem normalized_rank_on {h} (hh : 0 < h) (hh1 : h < 1/2)
    B lam a b n m {V : Set PressureStream.Plane}
    (hV : ∀ s ∈ V, 0 < s.1) :
    RankOn V (bandSlowEquiv h n m) (bandScale n m) (bandVelocityScale h n m)
      (RankStateBounds.normalizedData (2*h) (CoordinateAlgebra.A h) B lam a b)
      (RankStateBounds.normalizedData (2*h) (CoordinateAlgebra.A h) B lam a b) n m := by
  have hQ : 0 < ChartScales.Q n / ChartScales.Q m := div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)
  have hA (s : PressureStream.Plane) (hs : s ∈ V) : 0 < (bandSlowEquiv h n m s).1 :=
    mul_pos hQ (hV s hs)
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s hs
  · change VariableGaugeMean.qLength (2*h) s =
          (bandScale n m)⁻¹ * VariableGaugeMean.qLength (2*h) (bandSlowEquiv h n m s)
    rw [qLength_bandSlowEquiv hh hh1 n m (hV s hs), inv_mul_cancel_left₀ (bandScale_pos n m).ne']
  · change SimilarityCoordinates.coordinateQ (2*h) s ^ (-CoordinateAlgebra.A h) =
          (ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.A h *
            SimilarityCoordinates.coordinateQ (2*h)
              ((ChartScales.Q n / ChartScales.Q m)*s.1,
                (ChartScales.Q n / ChartScales.Q m)^CoordinateAlgebra.D h*s.2) ^ (-CoordinateAlgebra.A h)
    rw [SimilarityHomogeneity.coordinateQ_scale_h hh hh1 hQ (hV s hs),
      Real.mul_rpow hQ.le (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) (hV s hs)).1.le,
      ← mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  · change MeanRankUpdate.shapedAmplitude B (SimilarityCoordinates.coordinateEta (2*h) s) =
          MeanRankUpdate.shapedAmplitude B (SimilarityCoordinates.coordinateEta (2*h)
            ((ChartScales.Q n / ChartScales.Q m)*s.1,
              (ChartScales.Q n / ChartScales.Q m)^CoordinateAlgebra.D h*s.2))
    rw [SimilarityHomogeneity.coordinateEta_scale_h hh hh1 hQ (hV s hs)]
  · exact (VariableGaugeMean.qLength_pos (by linarith) (by linarith) (hA s hs)).ne'
  · exact (Real.rpow_pos_of_pos
          (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) (hA s hs)).1 _).ne'

/-! ## All five rows, against the full base -/

end NavierStokes.RankStateCoherence
