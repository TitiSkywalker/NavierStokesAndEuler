module

public import Euler.SmoothTimeField
public import Init.Prelude

@[expose] public section

/-! Norms of literal derivative coefficient paths. Currying incurs no
constant, and the bound is uniform in both the time and label variables. -/

noncomputable section

open scoped BoundedContinuousFunction

universe u

namespace SmoothTimeField
open scoped BoundedContinuousFunction

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

local instance instNormedAddCommGroupContinuousMultilinearMapRealFin_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFin_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousMultilinearMapRealFin_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousMultilinearMapFin_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousMultilinearMapRealFinContinuousLinearMapId_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousMultilinearMapFinContinuousLinearMapId_SmoothTimeFieldDerivativeBounds (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] (E →L[ℝ] V))) := inferInstance

end SmoothTimeField
