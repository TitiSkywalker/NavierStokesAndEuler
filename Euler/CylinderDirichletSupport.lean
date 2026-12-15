module
public import Euler.CylinderDirichletNaturality
import Euler.LpOperatorFieldAlgebra
import Euler.MeanGradientTestSpace
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Spatial support is preserved by the actual zero-endpoint history inverse. -/

noncomputable section

namespace EulerLpCylinderTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderPaths

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (S : Set Space) (hS : MeasurableSet S)

def spatialCutoff : CylinderL2 P V →L[ℝ] CylinderL2 P V :=
  cutoffOperator (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

theorem spatialCutoff_fix (u : CylinderL2 P V) :
    u ∈ Supported P V S hS ↔ spatialCutoff P S hS u = u :=
  (mem_supportedSpace_iff (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS) u).trans eq_comm

theorem spatialCutoff_adjoint [CompleteSpace V] :
    (spatialCutoff (V := V) P S hS).adjoint = spatialCutoff P S hS :=
  cutoffOperator_adjoint (liftMeasure P) (spatialSet P S) (spatialSet_measurable P S hS)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
theorem spatialCutoff_path_fix (f : C(K,CylinderL2 P V))
    (hf : ∀ t, f t ∈ Supported P V S hS) :
    (spatialCutoff P S hS).compLeftContinuous ℝ K f = f := by
  apply ContinuousMap.ext
  intro t
  exact (spatialCutoff_fix P S hS (f t)).1 (hf t)

end EulerLpCylinderTranslation

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerLiftedGradientSpace EulerLpCylinderTranslation EulerLpCylinderRectangular
  EulerLpCylinderPaths EulerLpSupportedSubspace EulerTimeLp EulerTimeLpBoundedMap

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E) (S : Set Space) (hS : MeasurableSet S)

omit [CompleteSpace U] [CompleteSpace E] in
theorem frame_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frame P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.frame P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.Q t)) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem frameDerivative_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frameDerivative P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.frameDerivative P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.Q₁ t)) u

omit [CompleteSpace U] [CompleteSpace E] in
theorem hessian_cutoff (t : Icc (0 : ℝ) T) (u : CylinderL2 P E) :
    D.hessian P t (spatialCutoff P S hS u) = spatialCutoff P S hS (D.hessian P t u) :=
  EulerLpOperatorField.full_cutoff (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (fieldLift P (D.H t)) u

theorem frame_cutoff_back (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frame P t ((spatialCutoff P S hS).adjoint u) =
      (spatialCutoff P S hS).adjoint (D.frame P t u) := by
  rw [spatialCutoff_adjoint,spatialCutoff_adjoint]
  exact D.frame_cutoff P S hS t u

theorem frameDerivative_cutoff_back (t : Icc (0 : ℝ) T) (u : CylinderL2 P U) :
    D.frameDerivative P t ((spatialCutoff P S hS).adjoint u) =
      (spatialCutoff P S hS).adjoint (D.frameDerivative P t u) := by
  rw [spatialCutoff_adjoint,spatialCutoff_adjoint]
  exact D.frameDerivative_cutoff P S hS t u

variable (f : C(Icc (0 : ℝ) T,CylinderL2 P E))
  (hf : ∀ t, f t ∈ Supported P E S hS)

include hf in
theorem velocityPath_supported (t : Icc (0 : ℝ) T) :
    D.velocityPath P (pathLp T D.time_pos.le f) t ∈ Supported P U S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.continuousVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

include hf in
theorem physicalVelocity_supported (t : Icc (0 : ℝ) T) :
    D.physicalVelocity P f t ∈ Supported P E S hS := by
  apply (spatialCutoff_fix P S hS _).2
  have h := D.physicalVelocity_intertwines P D (spatialCutoff P S hS) (spatialCutoff P S hS)
    (D.frame_cutoff P S hS) (D.frameDerivative_cutoff P S hS)
    (D.frame_cutoff_back P S hS) (D.frameDerivative_cutoff_back P S hS)
    (D.hessian_cutoff P S hS) f t
  rw [spatialCutoff_path_fix P S hS f hf] at h
  exact h.symm

end EulerCylinderDirichlet.Coefficients
