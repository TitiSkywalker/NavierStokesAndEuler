module

public import NavierStokes.StateReindex
public import NavierStokes.HarmonicWaveInteraction
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Actual harmonic divergence under a change of product association

The same complex single-mode field is pulled back along the cylinder
isometry. Its genuine cylindrical divergence is preserved, including the
transported radial and axial directions. No new divergence premise is
needed for the associated particular-solver coordinates.
-/

noncomputable section

namespace NavierStokes.ModeSolenoidalReindex

open HarmonicCalculus WeightedClasses

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem liftDirection_pull (e : D ≃ₗᵢ[ℝ] E) V :
    HarmonicResidual.liftDirection (StateReindex.vector e V) =
      StateReindex.vector (StateReindex.cylinder e) (HarmonicResidual.liftDirection V) := by aesop

theorem cylindricalDivergence_pull e R
    Vr Vθ Vz (a : E → ComplexVector) (x : D) :
    cylindricalDivergence (fun y => R (e y)) (StateReindex.vector e Vr)
      (StateReindex.vector e Vθ) (StateReindex.vector e Vz) (fun y => a (e y)) x =
      cylindricalDivergence R Vr Vθ Vz a (e x) := by simp [cylindricalDivergence, StateReindex.along_pull_component]

theorem modeSolenoidal_pull (e : D ≃ₗᵢ[ℝ] E) {s}
    {c} {b}
    (hb : HarmonicWaveInteraction.ModeSolenoidal s c b) :
    HarmonicWaveInteraction.ModeSolenoidal (ParticularWaveBounds.reindexStrip e s)
      (StateReindex.context e c) (StateReindex.block e b) := by
  intro j hj n p hp
  rw [(fun e
      c b
      j n p ↦ show cylindricalDivergence ((StateReindex.context e c).operators.radius ·.1)
        (HarmonicResidual.liftDirection
          (HarmonicResidual.contextFrame (StateReindex.context e c) n).radial)
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection
          (HarmonicResidual.contextFrame (StateReindex.context e c) n).axial)
        (HarmonicWaveInteraction.singleMode (StateReindex.block e b) j n) p =
      cylindricalDivergence (c.operators.radius ·.1)
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
        (HarmonicWaveInteraction.singleMode b j n) (StateReindex.cylinder e p) by
      rw [StateReindex.contextFrame_pull, (fun e b
          j n ↦ show HarmonicWaveInteraction.singleMode (StateReindex.block e b) j n =
            fun x => HarmonicWaveInteraction.singleMode b j n (StateReindex.cylinder e x) by
          funext x i
          simp only [HarmonicWaveInteraction.singleMode, HarmonicResidual.vectorField,
            HarmonicFields.field, HarmonicFields.evaluate_single,
            HarmonicWaveInteraction.amplitude, HarmonicMeanInteraction.blockAmplitude,
            StateReindex.block, StateReindex.realCoefficients_pull,
            StateReindex.coefficients_apply, StateReindex.cylinder_apply])]
      change cylindricalDivergence (fun q => c.operators.radius (e q.1))
        (HarmonicResidual.liftDirection (StateReindex.vector e (HarmonicResidual.contextFrame c n).radial))
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection (StateReindex.vector e (HarmonicResidual.contextFrame c n).axial))
        (fun q => HarmonicWaveInteraction.singleMode b j n (StateReindex.cylinder e q)) p = _
      rw [liftDirection_pull, liftDirection_pull, ← (show StateReindex.vector (StateReindex.cylinder e)
       (HarmonicResidual.angularDirection (D := E)) = HarmonicResidual.angularDirection by
          funext x
          change (e.symm 0, (1 : ℝ)) = (0, 1)
          rw [map_zero])]
      exact cylindricalDivergence_pull (StateReindex.cylinder e)
        (fun q => c.operators.radius q.1)
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
        (HarmonicWaveInteraction.singleMode b j n) p)]
  exact hb j hj n (StateReindex.cylinder e p) hp

end NavierStokes.ModeSolenoidalReindex
