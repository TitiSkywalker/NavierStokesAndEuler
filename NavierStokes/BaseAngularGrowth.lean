module
public import NavierStokes.ModulatedProfileAssembly
import NavierStokes.AnnularAuxiliary
import NavierStokes.AssembledSlowBase
import NavierStokes.NominalConeAssembly
import Std.Time.DateTime.Timestamp
set_option backward.proofsInPublic true
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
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
