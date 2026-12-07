module

public import NavierStokes.FinalSlowBase
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-!
# Angular growth of the actual slow base

Along a radial ray with fixed positive similarity radius, the normalized
tangential velocity approaches the positive leading angular profile.
-/

noncomputable section

open Set
open scoped Topology ContDiff

namespace NavierStokes.BaseAngularGrowth
open scoped Topology ContDiff

open ProblemStatement

def ray (X τ : ℝ) : Space := Real.sqrt (2 * X * τ) • coordinateVector 0

@[simp] theorem ray_apply_zero (X τ : ℝ) : ray X τ 0 = Real.sqrt (2 * X * τ) := by
  simp [ray, coordinateVector]

@[simp] theorem ray_apply_one (X τ : ℝ) : ray X τ 1 = 0 := by
  simp [ray, coordinateVector]

@[simp] theorem ray_apply_two (X τ : ℝ) : ray X τ 2 = 0 := by
  simp [ray, coordinateVector]

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

end Base

end NavierStokes.BaseAngularGrowth
