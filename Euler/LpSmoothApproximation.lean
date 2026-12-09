module

public import Euler.LpSpatialCutoff
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.LpDerivativeBundling

@[expose] public section

/-! Compact approximation proves actual translation differentiability for noncompact smooth L² fields. -/

noncomputable section

namespace EulerLpTranslation

open MeasureTheory EulerSmoothLimit EulerNoncompactTransport EulerLpDerivative Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cutoffLp (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) : L2Space V :=
  compactField (cutoffField f n) (cutoffField_compact f n) (cutoffField_smooth f hf n)

def cutoffDerivativeLp (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    L2Space (Space →L[ℝ] V) :=
  compactDerivative (cutoffField f n) (cutoffField_compact f n) (cutoffField_smooth f hf n)

theorem cutoffDerivativeLp_ae (f : Space → V) hf n :
    cutoffDerivativeLp f hf n =ᵐ[volume] fderiv ℝ (cutoffField f n) :=
  compactDerivative_ae _ _ _

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem cutoffDerivativeLp_tendsto (f : Space → V) hf
    (hLp : MemLp f 2 volume) (hDLp : MemLp (fderiv ℝ f) 2 volume) :
    Tendsto (cutoffDerivativeLp f hf) atTop (𝓝 (hDLp.toLp (fderiv ℝ f))) := by
  obtain ⟨M, hM0, hM⟩ := cutoff_derivative_bound
  apply EulerLpConvergence.tendsto_of_dominated volume (cutoffDerivativeLp f hf)
    (hDLp.toLp (fderiv ℝ f)) (fun n => fderiv ℝ (cutoffField f n)) (fderiv ℝ f)
    (cutoffDerivativeLp_ae f hf) hDLp.coeFn_toLp
    (fun x => ‖fderiv ℝ f x‖ + M * ‖f x‖) (hDLp.norm.add (hLp.norm.const_mul M))
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    rw [cutoffField_fderiv f hf]
    rw [(show cutoff n x • fderiv ℝ f x + (fderiv ℝ (cutoff n) x).smulRight (f x) - fderiv ℝ f x =
        (cutoff n x - 1) • fderiv ℝ f x + (fderiv ℝ (cutoff n) x).smulRight (f x) by
        rw [sub_smul, one_smul]
        abel)]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul]
      simpa [one_mul] using mul_le_mul_of_nonneg_right (cutoff_sub_one_norm n x) (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right ((fun n x ↦ ((hM n x).trans ((mul_le_mul_of_nonneg_left (cutoffScale_le_one n) hM0).trans_eq (mul_one M)) : ‖fderiv ℝ (cutoff n) x‖ ≤ M)) n x) (norm_nonneg _)
  · exact Eventually.of_forall (cutoffField_fderiv_tendsto f hf)

/-- No compact support assumption is needed once the actual field and its actual derivative lie in L². -/
theorem smooth_hasFDerivAt (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) (hDLp : MemLp (fderiv ℝ f) 2 volume) :
    HasFDerivAt (fun a => translation a (hLp.toLp f))
      (derivativeMap volume (hDLp.toLp (fderiv ℝ f))) 0 := by
  apply translation_hasFDerivAt_limit (cutoffLp f hf)
    (fun n => derivativeMap volume (cutoffDerivativeLp f hf n))
    (hLp.toLp f) (derivativeMap volume (hDLp.toLp (fderiv ℝ f)))
  · intro n
    exact compactField_hasFDerivAt _ _ _
  · exact (show Tendsto (cutoffLp f hf) atTop (𝓝 (hLp.toLp f)) by
      apply EulerLpConvergence.tendsto_of_dominated volume (cutoffLp f hf) (hLp.toLp f)
        (cutoffField f) f ((fun f hf n ↦ (compactField_ae _ _ _ : cutoffLp f hf n =ᵐ[volume] cutoffField f n)) f hf) hLp.coeFn_toLp (‖f ·‖) hLp.norm
      · apply Eventually.of_forall
        intro n
        apply Eventually.of_forall
        intro x
        rw [(show cutoffField f n x - f x = (cutoff n x - 1) • f x by simp [cutoffField, sub_smul, one_smul]), norm_smul]
        simpa [one_mul] using mul_le_mul_of_nonneg_right (cutoff_sub_one_norm n x) (norm_nonneg _)
      · exact Eventually.of_forall (cutoffField_tendsto f))
  · exact (derivativeBundling volume).continuous.continuousAt.tendsto.comp
      (cutoffDerivativeLp_tendsto f hf hLp hDLp)

end EulerLpTranslation
