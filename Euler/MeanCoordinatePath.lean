module

public import Euler.MeanClassicalTime
public import Euler.MeanStrongGevrey
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Euler.TimeH1ReconstructionNaturality

@[expose] public section

/-!
# Actual continuous coordinate-velocity spatial orbits

The coordinate velocity is reconstructed from its genuine L² value and
acceleration. Consequently its uniform-time spatial derivatives have the
same fixed H¹ trace bound as the physical velocity.
-/

noncomputable section

namespace EulerMeanCoordinatePath

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerTimeLp EulerTimeH1Reconstruction EulerGevrey
open scoped ContDiff

/-- Spatial translation of continuous solenoidal coordinate paths. -/
def coordinatePathTranslation (T : ℝ) (a : Space) :
    C(Icc (0 : ℝ) T,solenoidalSpace) →L[ℝ] C(Icc (0 : ℝ) T,solenoidalSpace) :=
  (solenoidalTranslation a).toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)

@[simp] theorem coordinatePathTranslation_apply T a
    p t :
    coordinatePathTranslation T a p t = solenoidalTranslation a (p t) := rfl

end EulerMeanCoordinatePath

namespace EulerMeanVariationalInverse.StrongMeanEvolution

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal EulerMeanTimeTranslation
  EulerMeanCoordinatePath EulerTimeLp EulerTimeH1Reconstruction EulerGevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

theorem coordinateVelocityPath_eq_reconstruction (hTpos : 0 < T) :
    s.coordinateVelocityPath = reconstruction T hT (s.velocityLp,s.acceleration) := by
  apply ContinuousMap.ext
  intro t
  exact (reconstruction_eq_path T hTpos s.velocityLp s.acceleration s.velocity
    s.velocity_ac s.velocity_ae s.velocity_derivative t).symm

theorem coordinateVelocityPath_orbit_eq (hTpos : 0 < T) :
    (fun a => coordinatePathTranslation T a s.coordinateVelocityPath) =
      fun a => reconstruction T hT
        (timeSolenoidalTranslation T a s.velocityLp, timeSolenoidalTranslation T a s.acceleration) := by
  funext a
  exact (congrArg (coordinatePathTranslation T a) (s.coordinateVelocityPath_eq_reconstruction hTpos)).trans
    ((fun T hT a
      (p q : TimeLp T solenoidalSpace) ↦ show coordinatePathTranslation T a (reconstruction T hT (p,q)) =
        reconstruction T hT (timeSolenoidalTranslation T a p, timeSolenoidalTranslation T a q) by
        apply ContinuousMap.ext
        intro t
        apply (reconstruction_timeLift T hT (solenoidalTranslation a).toContinuousLinearMap p q t).symm) T hT a s.velocityLp s.acceleration)

/-- Uniform-time coordinate orbit regularity comes from the actual H¹ data. -/
theorem coordinateVelocityPath_translation_contDiff (hTpos : 0 < T) {n}
    (hv : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a s.velocityLp))
    (ha : ContDiff ℝ n (fun a => timeSolenoidalTranslation T a s.acceleration)) :
    ContDiff ℝ n (fun a => coordinatePathTranslation T a s.coordinateVelocityPath) := by simp_all [s.coordinateVelocityPath_orbit_eq, reconstruction_contDiff]

end EulerMeanVariationalInverse.StrongMeanEvolution
