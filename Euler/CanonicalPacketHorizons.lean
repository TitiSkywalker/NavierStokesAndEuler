module

public import Euler.PacketFiniteLifespan
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Every packet horizon covers the canonical lifespan

The horizons of the actual recursive family decrease. If its limiting
datum had an evolution through any one of those horizons, comparison
with the tail of the packet family would bound the divergent activation
gradients. This applies the proved varying-horizon H³ stability theorem.
-/

noncomputable section

namespace EulerPacketInduction

open Set Filter EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerPhysicalL2Scaling EulerOrdinarySobolev EulerSmoothL2Series
  EulerPacketSourceScaleSequence
open scoped Topology

theorem lifespan_le_packet_horizon n :
    lifespan.duration ≤ (packets n).parent.T := by
  by_contra h
  exact (fun N ↦ show ¬ HasEulerEvolution initialDatum (packets N).parent.T by
      rintro ⟨hT,U,hU₀⟩
      let durations : ℕ → ℝ := fun n => (packets (n+N)).parent.T
      let hD : ∀ n, 0 ≤ durations n := fun n => (packets (n+N)).parent.T_pos.le
      let hDT : ∀ n, durations n ≤ (packets N).parent.T :=
        fun n => (show Antitone (fun n => (packets n).parent.T) by
            apply antitone_nat_of_succ_le
            intro n
            rw [(fun n ↦ show (packets (n+1)).parent.T = (packets n).nextHorizon by
                rw [(packets (n+1)).horizon_eq]
                have ht : (packets (n+1)).time = (packets n).nextTime :=
                  stages_time constructionScales le_rfl le_rfl n
                rw [ht]
                rfl)]
            exact (packets n).nextHorizon_le) (by omega)
      let V : ∀ n, Evolution (durations n) (hD n) :=
        fun n => (packets (n+N)).state.regularity.ordinaryEvolution
      let times : ∀ n, Icc (0 : ℝ) (durations n) :=
        fun n => ⟨(packets (n+N)).time,(packets (n+N)).time_nonneg,
          (packets (n+N)).time_lt.le⟩
      apply U.no_gradient_escape_of_initial_tendsto_varying durations hD hDT V (show Tendsto (fun n => tensorNorm 3
          ((U.restrictTime (durations n) (hD n) (hDT n)).difference (V n)
            ⟨0,le_rfl,hD n⟩)) atTop (𝓝 0) by
          simpa [(fun n ↦ show tensorNorm 3 ((U.restrictTime (durations n) (hD n) (hDT n)).difference
            (V n) ⟨0,le_rfl,hD n⟩) =
          derivativeSum 3 ((fun x => (packets (n+N)).state.evolution.velocity (0,x)) -
            initialDatum.field) by
              rw [tensorNorm_eq_derivativeSum,(fun n ↦ show (((U.restrictTime (durations n) (hD n) (hDT n)).difference (V n))
                  ⟨0,le_rfl,hD n⟩).field =
                (fun x => (packets (n+N)).state.evolution.velocity (0,x))-initialDatum.field by
                  funext x
                  rw [Evolution.difference,fieldSub_field]
                  change ((packets (n+N)).state.regularity.velocity
                    ⟨0,le_rfl,(packets (n+N)).parent.T_pos.le⟩).field x -
                      (U.velocity ⟨0,le_rfl,hT.le⟩).field x = _
                  rw [hU₀,← (packets (n+N)).state.regularity.velocity_match
                    ⟨0,le_rfl,(packets (n+N)).parent.T_pos.le⟩ x]
                  rfl)]), Function.comp_def] using
            (initialDatum_Hm 3).comp (tendsto_add_atTop_nat N)) times
      rw [(show (fun n => ‖fderiv ℝ ((V n).velocity (times n)).field 0‖) =
          fun n => (packets (n+N)).activationGradient by
          funext n
          rw [(fun n ↦ ((funext (fun x => ((packets (n+N)).state.regularity.velocity_match (times n) x).symm)) : ((V n).velocity (times n)).field =
            fun x => (packets (n+N)).state.evolution.velocity ((packets (n+N)).time,x)))]
          rfl)]
      exact packets_gradient_atTop.comp (tendsto_add_atTop_nat N)) n
    (lifespan.shorter (packets n).parent.T (packets n).parent.T_pos (lt_of_not_ge h))

end EulerPacketInduction
