module
public import Euler.PacketPointJets
public import Euler.FiniteGradeDiagonal
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The graded expansion and tail estimate for the actual normalized momentum expression. -/

noncomputable section

namespace EulerPacketPointJets

open Finset EulerSmoothLimit EulerFiniteGrades EulerPacketResidual

end EulerPacketPointJets
