module

public import NavierStokes.OutgoingCone
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! # The admissible cone starts during the negative-slope transition

The literal schedule has negative logarithmic slope immediately after
`dropLength + 1`. Its actual radial cone coefficient is then greater than
two. Combining this identity with the already constructed relaxed cone
gives the missing transition interval, with the same profile and radius.
-/

noncomputable section

open Set
open scoped Topology

namespace NavierStokes.OutgoingNegativeSlopeCone
open scoped Topology

open OutgoingSchedule OutgoingTail OutgoingCone
open UniformAngularReset (ResetWitness)
open OutgoingEntranceCone (coneA)

def trueWindowFromTransition (d : TailData) : Set (ℝ × ℝ) :=
  Ioc (d.core.dropLength + 1) (cleanEnd d) ×ˢ Icc (-1) 1

structure FullCleanOutgoingCone {d : TailData} {K : ℝ} (w : ResetWitness d K)
    (XR left : ℝ) : Prop extends CleanOutgoingCone w XR left where
  true_from_transition : ∀ p ∈ trueWindowFromTransition d,
    TrueAt w (CorrectedPulseAmplitude.amplitude d w.coefficients) XR p

end NavierStokes.OutgoingNegativeSlopeCone
