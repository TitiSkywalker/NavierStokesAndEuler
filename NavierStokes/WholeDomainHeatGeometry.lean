module

public import NavierStokes.WholeDomainPhysicalCompact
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
public import Init.Tactics
public import NavierStokes.SlowBaseEndpoint
open Real

@[expose] public section

/-! # Parabolic normalization of the entire exterior heat region -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds
open scoped Topology ContDiff BigOperators

open ProblemStatement PhysicalWaveSum

attribute [local simp] smul_smul

def parabolicLinear (a : ℝ) (ha : 0 < a) : SpaceTime ≃L[ℝ] SpaceTime where
  toFun w := (a⁻¹ * w.1, (sqrt a)⁻¹ • w.2)
  invFun w := (a * w.1, sqrt a • w.2)
  left_inv w := by
    ext <;> simp [ha.ne', (sqrt_pos.2 ha).ne']
  right_inv w := by
    ext <;> simp [ha.ne', (sqrt_pos.2 ha).ne']
  map_add' u w := by ext <;> simp [mul_add, smul_add]
  map_smul' c w := by ext <;> simp [mul_assoc, mul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rescaleOffset (a z : ℝ) : SpaceTime :=
  (1 - a⁻¹, -((sqrt a)⁻¹ * z) • coordinateVector 2)

def rescale (a : ℝ) (ha : 0 < a) (z : ℝ) (w : SpaceTime) : SpaceTime :=
  parabolicLinear a ha w + rescaleOffset a z

@[simp] theorem rescale_time a ha z w :
    (rescale a ha z w).1 = 1 - (1 - w.1) / a := by
  change a⁻¹ * w.1 + (1-a⁻¹) = _
  ring

@[simp] theorem rescale_space a ha z w :
    (rescale a ha z w).2 = (sqrt a)⁻¹ • (w.2 - z • coordinateVector 2) := by
  change (sqrt a)⁻¹ • w.2 + -((sqrt a)⁻¹ * z) • coordinateVector 2 = _
  simp [sub_eq_add_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end NavierStokes.WholeDomainHeatBounds
