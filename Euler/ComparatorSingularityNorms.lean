module

public import Euler.SolutionDefinitions
public import Euler.EulerSingularity
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-! The extended spatial suprema in the independent challenge agree with the
ordinary development's bounded-function norms on every smooth Sobolev slice. -/

noncomputable section

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerMeanBoundary EulerMeanCutoffCurl
open scoped ENNReal Topology ContDiff BoundedContinuousFunction

namespace Euler.ComparatorBridge
open scoped ENNReal Topology ContDiff BoundedContinuousFunction

theorem iSup_ofReal_norm_boundedContinuousFunction
    {X V} [TopologicalSpace X] [NormedAddCommGroup V]
    (f : X →ᵇ V) :
    (⨆ x, ENNReal.ofReal ‖f x‖) = ENNReal.ofReal ‖f‖ := by simp [ofReal_norm, f.enorm_eq_iSup_enorm]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem velocityC1Norm_eq (A : SmoothL2Field Space) :
    velocityC1Norm A.field =
      ENNReal.ofReal (‖finiteField A‖ + ‖finiteField A.derivative‖) := by
  unfold velocityC1Norm
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  congr 1
  · grind [finiteField_apply, iSup_ofReal_norm_boundedContinuousFunction]
  · simpa [finiteField_apply, derivative] using
      iSup_ofReal_norm_boundedContinuousFunction (finiteField A.derivative)

theorem vorticityNorm_eq A :
    vorticityNorm A.field = ENNReal.ofReal (EulerOrdinarySobolev.vorticityNorm A) := by
  unfold vorticityNorm EulerOrdinarySobolev.vorticityNorm
  rw [(fun u hu ↦ show vorticity u = vectorCurl u by
      funext x
      exact (vectorCurl_eq_matrix u x (hu.differentiable (by simp) x)).symm) A.field A.smooth]
  simpa [finiteField_apply, EulerOrdinarySobolev.vorticityField_apply] using
    iSup_ofReal_norm_boundedContinuousFunction
      (finiteField (EulerOrdinarySobolev.vorticityField A))

end Euler.ComparatorBridge
