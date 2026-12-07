module

public import NavierStokes.ActualCurrentParticularBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Bounds on the open profile annulus extend to its closed edges while
the physical similarity scale and the dyadic band remain fixed. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.CurrentPhysicalRadialClosure
open scoped Topology ContDiff

open ProblemStatement PhysicalWaveSum ActualCurrentWaveSupport

/-- Change only the transverse coordinates. -/
def radialScale (w : SpaceTime) (c : ℝ) : SpaceTime :=
  (w.1, c • w.2 + ((1 - c) * w.2 2) • EuclideanSpace.single 2 1)

@[simp] theorem radialScale_one (w : SpaceTime) : radialScale w 1 = w := by
  simp [radialScale]

@[simp] theorem radialScale_time (w : SpaceTime) (c : ℝ) : (radialScale w c).1 = w.1 := rfl

@[simp] theorem radialScale_axial (w : SpaceTime) (c : ℝ) :
    (radialScale w c).2 2 = w.2 2 := by
  simp only [radialScale, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ite_eq_left]
  ring

@[simp] theorem radialScale_q (h : ℝ) (w : SpaceTime) (c : ℝ) :
    physicalQ h (radialScale w c) = physicalQ h w := by
  simp only [physicalQ, SimilarityProfile.q, AxisymmetricFields.profilePoint,
    radialScale_time, radialScale_axial]

end NavierStokes.CurrentPhysicalRadialClosure
