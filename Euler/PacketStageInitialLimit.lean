module

public import Euler.PacketSourceScaleShift
public import Euler.PacketInitialSmoothLimit
public import Euler.PacketStageContradiction
public import Euler.PacketStageInputs
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.String.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public meta import Euler.PacketSourceScaleShift
public meta import Euler.PacketInitialSmoothLimit
public meta import Euler.PacketStageContradiction
public meta import Euler.PacketStageInputs
public meta import Aesop.BuiltinRules
public meta import Init.Core
public meta import Init.Data.Cast
public meta import Init.Data.Int.Basic
public meta import Init.Data.Int.Lemmas
public meta import Init.Data.Int.Order
public meta import Init.Data.Nat.Basic
public meta import Init.Data.String.Basic
public meta import Init.Data.Zero
public meta import Init.Ext
public meta import Init.Grind.Cases
public meta import Init.Grind.Ext
public meta import Init.Grind.Homo.Int
public meta import Init.Grind.Tactics
public meta import Init.Notation
public meta import Init.NotationExtra
public meta import Init.Omega.Coeffs
public meta import Init.Omega.Constraint
public meta import Init.Omega.Int
public meta import Init.Omega.LinearCombo
public meta import Init.Prelude
public meta import Init.SimpLemmas

@[expose] public section

/-! The literal initial increments of an actual stage family have one
smooth L² limit in every Sobolev order. The finite exceptional prefix
is retained in the initial velocity of stage one. -/

noncomputable section

namespace EulerPacketInduction.Stage

open Set Filter Finset EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerPhysicalL2Scaling EulerPacketInductionScales EulerPacketLowConstants
  EulerParentNeighborThreshold EulerPacketSourceScaleChoice EulerPacketSourceScaleSequence
  EulerPacketUniformFrequencyScales EulerNormalPacketParameters EulerTransverseFrameCoordinates
  EulerPacketBaseGuardScales
open scoped Topology

variable {q : ℕ} {B : ℝ} {S : Scales (q : ℝ) B} (P : ∀ n, Stage S n)
  (hq : requiredExponent ≤ q) (hB : commonThreshold gradientConstant hessianConstant ≤ B)

def initialTailInput (i : ℕ) :
    EulerPacketInitial.Input (referencePlane ((P (1+i)).joinedNormal (by omega))) :=
  (P (1+i)).joinedInput (by omega) hq hB

local notation "A" => initialTailInput P hq hB
local notation "J" => S.J+1
local notation "X" => scaleSequence S.J S.X 1

theorem initialTail_parameter (i : ℕ) :
    (A i).parameterSize ≤ parameterEnvelope J (sourceConstant 4) 320 20 1000 X i := by
  rw [parameterEnvelope_shift S.J S.j_one (sourceConstant 4) 320 20 1000 S.X 1 i]
  exact (P (1+i)).joinedInput_parameterSize (by omega) hq hB

theorem initialTail_scale (i : ℕ) : (A i).parent.ell=supportScale J X i := by
  rw [supportScale_shift]
  exact (P (1+i)).joinedInput_scale (by omega) hq hB

theorem initialTail_sigma (i : ℕ) : (A i).frame.sigma*scaleSequence J X i ≤ 2 := by
  rw [scaleSequence_shift]
  exact (P (1+i)).joinedInput_sigma_bound (by omega) hq hB

theorem initialTail_four (i : ℕ) : 4 ≤ frequency J X i := by
  rw [frequency_shift]
  exact (S.normal_frequency (1+i)).four

theorem initialTail_frequency (i : ℕ) : (A i).frequencyGuard (frequency J X i) := by
  rw [frequency_shift]
  exact (P (1+i)).joinedInput_frequency (by omega) hq hB

def initialBase : SmoothL2Field Space := (P 1).state.regularity.velocity (P 1).parent.zeroTime

def initialDataLimit : SmoothL2Field Space :=
  EulerPacketInitial.fullInitialLimit A J (by have h := S.stage_large; omega)
    (sourceConstant 4) 320 (sourceConstant_pos 4) (by norm_num) 20 1000 X (S.sequence_one 1)
    (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
    (initialTail_four (S := S)) (initialTail_frequency P hq hB) (initialBase P)

variable (hstep : ∀ n (hn : n ≠ 0),
  (fun x => (P (n+1)).state.evolution.velocity (0,x)) =
    (fun x => (P n).state.evolution.velocity (0,x))+
      (((P n).joinedInput hn hq hB).high (frequency S.J S.X n)+
        ((P n).joinedInput hn hq hB).mean (frequency S.J S.X n)))

include hstep

theorem initial_velocity_partial (N : ℕ) :
    (fun x => (P (1+N)).state.evolution.velocity (0,x)) =
      (initialBase P).field+EulerPacketInitial.initialPartial A J X N := by
  induction N with
  | zero =>
    funext x
    simpa only [Nat.add_zero,EulerPacketInitial.initialPartial,sum_range_zero,
      Pi.add_apply,add_zero,initialBase,EulerParentPacketFrames.Parent.zeroTime] using
      (P 1).state.regularity.velocity_match (P 1).parent.zeroTime x
  | succ N ih =>
    rw [show 1+(N+1)=(1+N)+1 by omega,hstep (1+N) (by omega),ih]
    funext x
    simp only [Pi.add_apply,EulerPacketInitial.initialPartial,sum_range_succ,
      frequency_shift,initialTailInput,add_assoc]

theorem initialDataLimit_Hm (s : ℕ) :
    Tendsto (fun n => derivativeSum s
      ((fun x => (P n).state.evolution.velocity (0,x))-(initialDataLimit P hq hB).field))
      atTop (𝓝 0) := by
  have hh := EulerPacketInitial.fullInitialLimit_Hm A J (by have h := S.stage_large; omega)
    (sourceConstant 4) 320 (sourceConstant_pos 4) (by norm_num) 20 1000 X (S.sequence_one 1)
    (initialTail_parameter P hq hB) (initialTail_scale P hq hB) (initialTail_sigma P hq hB)
    (initialTail_four (S := S)) (initialTail_frequency P hq hB) (initialBase P) s
  have ht : Tendsto (fun n => derivativeSum s
      ((fun x => (P (1+n)).state.evolution.velocity (0,x))-(initialDataLimit P hq hB).field))
      atTop (𝓝 0) := by
    simpa only [initial_velocity_partial P hq hB hstep,initialDataLimit] using hh
  apply (tendsto_add_atTop_iff_nat 1).mp
  have heq : (fun n => derivativeSum s
      ((fun x => (P (n+1)).state.evolution.velocity (0,x))-(initialDataLimit P hq hB).field)) =
      (fun n => derivativeSum s
        ((fun x => (P (1+n)).state.evolution.velocity (0,x))-(initialDataLimit P hq hB).field)) := by
    funext n
    rw [Nat.add_comm n 1]
  rw [heq]
  exact ht

theorem initialDataLimit_no_euler :
    ¬ ∃ U : EulerOrdinarySobolev.Evolution (baseHorizon S.J S.X)
        (baseHorizon_pos S.J S.j_one S.x_pos).le,
      (U.velocity ⟨0,le_rfl,(baseHorizon_pos S.J S.j_one S.x_pos).le⟩).field=
        (initialDataLimit P hq hB).field :=
  no_euler_evolution_of_initial_H3 P (initialDataLimit P hq hB).field
    (initialDataLimit_Hm P hq hB hstep 3)

end EulerPacketInduction.Stage
