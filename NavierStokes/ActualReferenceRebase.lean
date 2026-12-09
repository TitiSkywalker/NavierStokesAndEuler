module

public import NavierStokes.SubcoverPeriodicity
public import NavierStokes.ActualParticularStageControls
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Std.Data.DTreeMap.Internal.Balancing
public import Std.Data.DTreeMap.Internal.Operations
public import NavierStokes.ActualInitialCoherence
public import NavierStokes.PhysicalResidualNaturality

@[expose] public section

/-!
# Native reference data from the actual common-cover state

The current state at the reference band still uses that band's common cover.
The reference Volterra geometry, on the other hand, uses the native cover.
This file changes the free auxiliary coordinate before forming the reference
source.  The change acts on the entire current residual, including its
Gaussian and alias inputs.
-/

noncomputable section

namespace NavierStokes.ActualReferenceRebase

open Set Function Filter WeightedClasses CorrectionState HarmonicFields HarmonicCalculus
open CommonCoverSolve TorusInverse PhysicalParticularWave
open scoped ContDiff Topology BigOperators ComplexConjugate


/-! ## Pullback of the actual state through an invertible linear map -/

section Pullback

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def pullCoefficients (e : D ≃L[ℝ] E) (a : Coefficients E) : Coefficients D :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun f : E → ℂ => fun x => f (e x)) rfl a.coeff)

@[simp] theorem pullCoefficients_apply e (a : Coefficients E)
    j (x : D) : pullCoefficients e a j x = a j (e x) := rfl

noncomputable def pullWave (e : D ≃L[ℝ] E) (a : LinearWaveBounds.WaveCoefficients E) :
    LinearWaveBounds.WaveCoefficients D where
  radius n x := a.radius n (e x)
  radialBase n x := a.radialBase n (e x)
  frequencyBase n x := a.frequencyBase n (e x)
  axialBase n x := a.axialBase n (e x)
  phase n x := a.phase n (e x)
  amplitude n x := a.amplitude n (e x)
  pressure n x := a.pressure n (e x)
  frequency := a.frequency

noncomputable def pullDirections (e : D ≃L[ℝ] E) (d : LinearWaveBounds.GraphDirections E) :
    LinearWaveBounds.GraphDirections D where
  radial := e.symm d.radial
  auxiliary := e.symm d.auxiliary
  axial := e.symm d.axial
  angular := e.symm d.angular
  slow := e.symm d.slow
  fast := e.symm d.fast
  radialScale := d.radialScale
  fastScale := d.fastScale
  radialProfile x := d.radialProfile (e x)

end Pullback

/-! ## A separate, genuine native-reference assembly -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def inverseCover (k : ℕ) : (P × Plane) ≃L[ℝ] (P × Plane) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr (coverPower k).symm

@[simp] theorem inverseCover_apply k (x : P × Plane) :
    inverseCover k x = (x.1, (coverPower k).symm x.2) := rfl

@[simp] theorem inverseCover_symm_apply k x :
    (inverseCover (P := P) k).symm x = (x.1, coverPower k x.2) := rfl

/-! ## Binding to the one actual initializer choice and current cycle state -/

open CorrectionInitialization CorrectionInitialization.ActualPrimary

variable {B N0 : ℕ}

/-! The native reference has its own actual frame and phase. -/

@[simp] theorem associatedToLift_symm_apply z :
    PhysicalResidualNaturality.associatedToLift.symm z =
      ((z.1, (z.2.1.2, z.2.1.1)), z.2.2) := rfl

@[simp] theorem cycleAssoc_apply z :
    CorrectionStep.cycleAssoc z = ((z.1, z.2.1), z.2.2) := rfl

@[simp] theorem cycleAssoc_symm_apply (z : PhysicalResidualNaturality.Associated) :
    CorrectionStep.cycleAssoc.symm z = (z.1.1, (z.1.2, z.2)) := rfl

attribute [local simp] ParticularWaveBounds.reindexVector

attribute [local simp] PhysicalResidualBridge.commonGraph

attribute [local simp] graphOperators

attribute [local simp] HarmonicResidual.contextFrame

attribute [local simp] CommonBaseContext.operators

attribute [local simp] CommonBaseContext.context

attribute [local simp] StateReindex.vector

attribute [local simp] commonContext

theorem associatedContext_frame B n :
    HarmonicResidual.contextFrame (ActualParticularStageControls.associatedContext (B := B)) n =
      PhysicalResidualNaturality.associatedFrame h (ChartScales.Q n) (CommonWindow.index h n) := by
  rw [ActualParticularStageControls.associatedContext, StateReindex.contextFrame_pull]
  unfold StateReindex.frame StateReindex.vector ParticularWaveBounds.reindexVector
    PhysicalResidualNaturality.associatedFrame PhysicalResidualNaturality.commonFrame
  congr 1 <;> funext x
  · simp [CommonBaseContext.reconstruction,
      CommonBaseContext.radialFrequency, PhysicalResidualBridge.ScaledGraph.radial, GraphCalculus.radialSpeed, RadialPullback.radialJacobian, PhysicalGraphBounds.radialDirection, vector,
      PhysicalResidualNaturality.associatedToLift_apply]
    rfl
  · simp [ChartScales.epsilon,
      PhysicalResidualBridge.ScaledGraph.axial]
  · simp [CommonBaseContext.fastCoefficient,
      PhysicalResidualBridge.ScaledGraph.temporal,
      PhysicalGraphBounds.timeDirection, vector, ChartScales.epsilon]

theorem ratioPower_self {Q} (hQ : 0 < Q) a : ratioPower Q Q a = 1 :=
  div_self (Real.rpow_pos_of_pos hQ a).ne'

/-! ## Dependence of a copy solve on one complete parameter fiber -/

section FiberLocality

open ParticularWaveBounds

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem real_copySolve_source_congr t
    f g G {a b} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q,Y) = g (q,Y)) copy Y :
    (realData t f).linearData.copySolve G hab copy (q,Y) =
      (realData t g).linearData.copySolve G hab copy (q,Y) := by
  apply CopySolveCompatibility.anchoredSolve_eq_of_sameInputs
  refine ⟨fun _ => rfl, ?_⟩
  intro z Z
  change t.linearData.forcingMap (q,z) (realPart (f (q,Z))) =
    t.linearData.forcingMap (q,z) (realPart (g (q,Z)))
  rw [hf Z]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem imag_copySolve_source_congr t
    f g G {a b} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q,Y) = g (q,Y)) copy Y :
    (imagData t f).linearData.copySolve G hab copy (q,Y) =
      (imagData t g).linearData.copySolve G hab copy (q,Y) := by
  apply CopySolveCompatibility.anchoredSolve_eq_of_sameInputs
  refine ⟨fun _ => rfl, ?_⟩
  intro z Z
  change t.linearData.forcingMap (q,z) (imagPart (f (q,Z))) =
    t.linearData.forcingMap (q,z) (imagPart (g (q,Z)))
  rw [hf Z]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem copyVelocity_source_congr t
    f g G {a b} (hab : a ≤ b)
    (q : Q) (hf : ∀ Y, f (q,Y) = g (q,Y)) copy Y :
    complexCopyVelocity t f G hab copy (q,Y) = complexCopyVelocity t g G hab copy (q,Y) := by
  simp [complexCopyVelocity, copyVelocity, real_copySolve_source_congr t f g G hab q hf,
    imag_copySolve_source_congr t f g G hab q hf]

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem commonVelocity_source_congr t
    f g G {a b} (hab : a ≤ b)
    cutoff (q : Q) (hf : ∀ Y, f (q,Y) = g (q,Y)) Y :
    commonVelocity t f G hab cutoff (q,Y) =
      commonVelocity t g G hab cutoff (q,Y) := by
  apply tsum_congr
  intro copy
  exact congrArg (cutoff (G.coordinates copy Y) • ·)
    (copyVelocity_source_congr t f g G hab q hf copy Y)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem commonPressure_source_congr t
    f g G {a b} (hab : a ≤ b)
    cutoff K (q : Q) (hf : ∀ Y, f (q,Y) = g (q,Y)) Y :
    commonPressure t f G hab cutoff K (q,Y) =
      commonPressure t g G hab cutoff K (q,Y) := by
  apply tsum_congr
  intro copy
  exact congrArg (cutoff (G.coordinates copy Y) • ·)
    ((fun t
      (f g : Q × Plane → ComplexVector) G {a b : ℝ} (hab : a ≤ b)
      q (hf : ∀ Y, f (q,Y) = g (q,Y)) copy K Y ↦ show complexCopyPressure t f G hab copy K (q,Y) = complexCopyPressure t g G hab copy K (q,Y) by
        simp [complexCopyPressure, copyPressure, copyPressureReal,
          real_copySolve_source_congr t f g G hab q hf,
          imag_copySolve_source_congr t f g G hab q hf]
        simp [realData, imagData, hf Y]) t f g G hab q hf copy K Y)

end FiberLocality

/-! ## Actual common-band comparison, without truncated reverse gaps -/

noncomputable def commonReferenceChart (l : ActualParticularStageControls.Label B N0) (n : ℕ) :
    PhysicalResidualNaturality.Associated ≃L[ℝ] PhysicalResidualNaturality.Associated :=
  (PhysicalResidualNaturality.associatedChart h (ChartScales.Q_pos n)
    (ChartScales.Q_pos (BaseChartJets.cellBand l.2)) (ActualParticularStageControls.gap l n)).trans
      (inverseCover (ActualParticularStageControls.gap l (BaseChartJets.cellBand l.2)))

@[simp] theorem commonReferenceChart_apply (l : ActualParticularStageControls.Label B N0)
    n z :
    commonReferenceChart l n z =
      (parameterChange h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) z.1,
        (coverPower (ActualParticularStageControls.gap l (BaseChartJets.cellBand l.2))).symm
          (coverPower (ActualParticularStageControls.gap l n) z.2)) := rfl

theorem associatedChart_stateChart n m k z :
    CorrectionStep.cycleAssoc.symm
      (PhysicalResidualNaturality.associatedChart h (ChartScales.Q_pos n) (ChartScales.Q_pos m) k z) =
      GaugeStateCoherence.bandChartEquiv h n m k (CorrectionStep.cycleAssoc.symm z) := by
  simp [PhysicalResidualNaturality.associatedChart_apply, cycleAssoc_symm_apply,
    GaugeStateCoherence.bandChartEquiv_apply, GaugeStateCoherence.bandSlowEquiv_apply,
    MeanChartCompatibility.coverMap_eq_coverPower, GaugeStateCoherence.bandScale_eq_ratioPower,
    parameterChange, ratioPower, Real.rpow_one,
    Real.div_rpow (ChartScales.Q_pos n).le (ChartScales.Q_pos m).le]

theorem assembly_source
    x
    (l : ActualParticularStageControls.Label B N0) j n
    (z : PhysicalResidualNaturality.Associated) :
    ParticularWaveAssembly.residualSource (ActualParticularStageControls.assembly x l).context
      (ActualParticularStageControls.assembly x l).state (ActualParticularStageControls.assembly x l).carrierBlock
      (ActualParticularStageControls.assembly x l).gaussianInput (ActualParticularStageControls.assembly x l).aliasInput
      j n z = ParticularWaveAssembly.residualSource (commonContext B) x.state
        (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
        j n (CorrectionStep.cycleAssoc.symm z) := by
  funext i
  exact congrArg (fun b => b.velocity n i j z)
    (StateReindex.residualBlock_pull CorrectionStep.cycleAssoc.symm (commonContext B) x.state
      (x.coefficients.blocks l) (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l))

theorem state_sourceWeight n m :
    GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m *
      GaugeStateCoherence.bandScale n m = sourceWeight h (ChartScales.Q n) (ChartScales.Q m) := by
  simpa [GaugeStateCoherence.bandVelocityScale_eq_ratioPower,
    GaugeStateCoherence.bandScale_eq_ratioPower, velocityWeight] using
      PhysicalResidualNaturality.weight_source (ChartScales.Q_pos n) (ChartScales.Q_pos m) h

/-! The reference operator identities hold on the entire free lift. -/

noncomputable def angleEmbed (v : PhysicalResidualNaturality.Associated) : WaveSpace :=
  ((v.1, 0), v.2)

theorem associatedDirections_radial B n (z : WaveSpace) :
    (ActualParticularStageControls.directions (B := B)).radialField n z =
      angleEmbed ((HarmonicResidual.contextFrame
        (ActualParticularStageControls.associatedContext (B := B)) n).radial (z.1.1,z.2)) := by
  simp only [ActualParticularStageControls.directions, ParticularWaveBounds.reindex_radialField,
    PrimaryResidualClass.directions_radial, ActualParticularStageControls.associatedContext,
    StateReindex.contextFrame_pull, ParticularWaveBounds.reindexVector,
    HarmonicResidual.liftDirection, StateReindex.frame, StateReindex.vector]
  rfl

theorem associatedDirections_axial B n (z : WaveSpace) :
    (ActualParticularStageControls.directions (B := B)).axialField
      (CorrectionStep.ParticularParameters.nativeStrip ActualParticularStageControls.associatedStrip) n z =
      angleEmbed ((HarmonicResidual.contextFrame
        (ActualParticularStageControls.associatedContext (B := B)) n).axial (z.1.1,z.2)) := by
  change (ChartScales.Q n ^ h) •
      (ActualParticularStageControls.nativeToFull.symm ((commonContext B).operators.eZ,0)) = _
  rw [← LinearIsometryEquiv.map_smul]
  simp only [Prod.smul_mk, smul_zero]
  rfl

/-! ## Reverse index order and the original recurrence interface -/

abbrev StateComparison (x : CorrectionStep.CycleState (ActualParticularStageControls.Label B N0))
    (V : Set Plane) (n m k : ℕ) : Prop :=
  PhysicalResidualNaturality.StateOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
    (GaugeStateCoherence.bandScale n m) x.state x.state n m

abbrev BlockComparison (x : CorrectionStep.CycleState (ActualParticularStageControls.Label B N0))
    (l : ActualParticularStageControls.Label B N0) (V : Set Plane) (n m k : ℕ) : Prop :=
  PhysicalResidualNaturality.BlockFieldsOn (PhysicalMeanDomain.slowDomain V)
    (GaugeStateCoherence.bandChartEquiv h n m k) (GaugeStateCoherence.bandVelocityScale h n m)
    (GaugeStateCoherence.bandScale n m) (x.coefficients.blocks l) (x.coefficients.blocks l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l)
    (x.coefficients.gaussian l) (x.coefficients.aliasCoefficients l) n m

/-! ## Regularity and support are transported, not postulated anew -/

/-! ## The unchanged target solve uses this native reference -/

/-- The literal current-source common coefficient in the actual stage. -/
noncomputable def actualCoefficients
    (x : CorrectionStep.CycleState (ActualParticularStageControls.Label B N0))
    (l : ActualParticularStageControls.Label B N0) (j : ℤ) : LinearWaveBounds.WaveCoefficients WaveSpace :=
  ((ActualParticularStageControls.parameters x l).copyData
    (ActualParticularStageControls.assembly x l).context (ActualParticularStageControls.assembly x l).state
    (ActualParticularStageControls.assembly x l).carrierBlock
    (ActualParticularStageControls.assembly x l).gaussianInput
    (ActualParticularStageControls.assembly x l).aliasInput j).common

/-! The full carrier uses the same rebase, including the angular integer. -/

theorem carrier_phase_rebase {K Kr J a theta phi psi : ℝ}
    (hK : K ≠ 0) (hKr : Kr ≠ 0) (hJ : J ≠ 0) (hphi : K * phi = Kr * psi) :
    (J * Kr) / (J * K) * (psi + a / Kr * theta) = phi + a / K * theta := by grind [mul_div_mul_left _ _ hJ, div_mul_eq_mul_div, mul_comm, mul_div_mul_left, div_eq_iff]

/-! Precisely the inherited lattice is retained. -/

end NavierStokes.ActualReferenceRebase
