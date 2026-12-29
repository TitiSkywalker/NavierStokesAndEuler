module
public import Euler.PacketFiniteLifespan
public import Euler.PacketFirstStageSupport
public import Euler.PacketInitialDatumSupport
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! A compactly supported, smooth, divergence-free initial velocity
whose ordinary smooth Euler solutions have a finite maximal horizon.
The separate continuation and vorticity criteria are not asserted here. -/

noncomputable section

namespace EulerPacketInduction

open Set EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerOrdinarySobolev EulerPacketBaseGuardScales
open scoped ContDiff

theorem initialDatum_support : tsupport initialDatum.field ⊆ Metric.closedBall 0 2 :=
  Stage.initialDataLimit_support_of_physical packets le_rfl le_rfl
    (constructionScales.firstForwardStage_initial_support le_rfl le_rfl)

theorem initialDatum_compact : HasCompactSupport initialDatum.field :=
  (isCompact_closedBall (0 : Space) 2).of_isClosed_subset (isClosed_tsupport _) initialDatum_support

theorem lifespan_le_one : lifespan.duration ≤ 1 :=
  lifespan_le_base.trans constructionScales.time_small

end EulerPacketInduction
