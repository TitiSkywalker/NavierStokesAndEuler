module

public import NavierStokes.UniformBlockBounds
public import NavierStokes.UniformHarmonicInteraction
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Exact transport of mean bounds and residual coefficient classes

Pullback along `e : D ≃ₗᵢ[ℝ] E` uses the actual state/context construction
from `StateReindex`.  Every derivative norm and every scalar majorant is
unchanged.  In particular, uniform constants are chosen before the label
both before and after reassociation.
-/

noncomputable section

namespace NavierStokes.MeanBoundsReindex

open Set Function Filter WeightedClasses LabelSumBounds
open scoped ContDiff Topology

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strip_roundtrip (e : D ≃ₗᵢ[ℝ] E) s :
    ParticularWaveBounds.reindexStrip e (ParticularWaveBounds.reindexStrip e.symm s) = s := by
  cases s
  simp only [ParticularWaveBounds.reindexStrip, preimage_preimage, e.symm_apply_apply]
  rfl

/-! ## Returning solver classes to the original chart -/

/-- Returning a uniform class retains the same constants chosen before
both the label and the band. -/
theorem uniformClass_return {F ι} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : D ≃ₗᵢ[ℝ] E) {s} {w} {α}
    {f : ι → ℕ → E → F}
    (hf : UniformClass (ParticularWaveBounds.reindexStrip e.symm s)
      (fun l n y => w l n (e.symm y)) α f) :
    UniformClass s w α (fun l n x => f l n (e x)) := by
  simpa [strip_roundtrip, e.symm_apply_apply] using (UniformBlockBounds.uniform_reindex e hf)

/-! ## Uniform classes of the actual harmonic residual -/

theorem uniformVelocity_pull {ι} (e : D ≃ₗᵢ[ℝ] E) {s}
    {P} {α} {b : ι → CorrectionState.HarmonicBlock E}
    (hb : UniformHarmonicInteraction.UniformVelocity s P α b) :
    UniformHarmonicInteraction.UniformVelocity (ParticularWaveBounds.reindexStrip e s)
      (fun l n x => P l n (e x)) α (fun l => StateReindex.block e (b l)) := by
  intro i j hj
  exact UniformBlockBounds.block_velocity_reindex e i j (hb i j hj)

/-- The actual residual is sent to the new chart along with its context,
state, carrier and both excluded error coefficient families. -/
theorem residualBlock_uniform_pull {ι} (e : D ≃ₗᵢ[ℝ] E)
    {s} {P} {α}
    c u
    (b : ι → CorrectionState.HarmonicBlock E) (G A : ι → HarmonicResidual.BlockCoefficients E)
    (hb : UniformHarmonicInteraction.UniformVelocity s P α
      (fun l => HarmonicResidual.residualBlock c u (b l) (G l) (A l))) :
    UniformHarmonicInteraction.UniformVelocity (ParticularWaveBounds.reindexStrip e s)
      (fun l n x => P l n (e x)) α
      (fun l => HarmonicResidual.residualBlock (StateReindex.context e c)
        (StateReindex.state e u) (StateReindex.block e (b l))
        (StateReindex.blockCoefficients e (G l)) (StateReindex.blockCoefficients e (A l))) := by grind [StateReindex.residualBlock_pull, uniformVelocity_pull]

section Association

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

end Association

end NavierStokes.MeanBoundsReindex
