module

public import Euler.BaseEulerParent
public import Euler.ParentPacketParity
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Oddness of the genuine base velocity propagates through its actual
flow to the base parent, using ODE uniqueness. -/

noncomputable section

namespace EulerBaseEulerParent.Input

open Set EulerSmoothLimit EulerSmoothBanachFlow EulerParentPacketFrames

variable (I : Input)

theorem oddData (hodd : ∀ t, Function.Odd (I.field.field t : Space → Space))
    ell hell hell1 : OddData (I.parent ell hell hell1) := { displacement := (fun (t : Icc (0 : ℝ) I.T) ↦ show Function.Odd (I.displacement.field t : Space → Space) by
      intro x
      rw [I.displacement_apply,I.displacement_apply,forward_odd I.T I.T_pos.le I.field hodd t]
      abel) }

end EulerBaseEulerParent.Input
