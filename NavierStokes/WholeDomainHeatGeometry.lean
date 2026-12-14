module
public import NavierStokes.PhysicalWaveSum
import NavierStokes.CommonCoverSolve
import NavierStokes.PhysicalGraphBounds
import NavierStokes.SimilarityProfile
import NavierStokes.SquaredPartition
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! # Parabolic normalization of the entire exterior heat region -/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WholeDomainHeatBounds

open ProblemStatement PhysicalWaveSum

def parabolicLinear (a : ℝ) (ha : 0 < a) : SpaceTime ≃L[ℝ] SpaceTime where
  toFun w := (a⁻¹ * w.1, (Real.sqrt a)⁻¹ • w.2)
  invFun w := (a * w.1, Real.sqrt a • w.2)
  left_inv w := by
    ext <;> simp [ha.ne', (Real.sqrt_pos.mpr ha).ne', smul_smul]
  right_inv w := by
    ext <;> simp [ha.ne', (Real.sqrt_pos.mpr ha).ne', smul_smul]
  map_add' u w := by ext <;> simp [mul_add, smul_add]
  map_smul' c w := by ext <;> simp [smul_smul, mul_assoc, mul_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rescaleOffset (a z : ℝ) : SpaceTime :=
  (1 - a⁻¹, -((Real.sqrt a)⁻¹ * z) • coordinateVector 2)

def rescale (a : ℝ) (ha : 0 < a) (z : ℝ) (w : SpaceTime) : SpaceTime :=
  parabolicLinear a ha w + rescaleOffset a z

@[simp] theorem rescale_time (a : ℝ) (ha : 0 < a) (z : ℝ) (w : SpaceTime) :
    (rescale a ha z w).1 = 1 - (1 - w.1) / a := by
  change a⁻¹ * w.1 + (1-a⁻¹) = _
  ring

@[simp] theorem rescale_space (a : ℝ) (ha : 0 < a) (z : ℝ) (w : SpaceTime) :
    (rescale a ha z w).2 = (Real.sqrt a)⁻¹ • (w.2 - z • coordinateVector 2) := by
  change (Real.sqrt a)⁻¹ • w.2 + -((Real.sqrt a)⁻¹ * z) • coordinateVector 2 = _
  simp [smul_smul, sub_eq_add_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

end NavierStokes.WholeDomainHeatBounds
