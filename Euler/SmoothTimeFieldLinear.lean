module

public import Euler.SmoothTimeFieldJoint
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Fixed bounded linear maps preserve the actual spatial and time jets of
smooth bounded coefficient paths. -/

noncomputable section


open scoped ContDiff BoundedContinuousFunction

universe u

namespace SmoothTimeField
open scoped ContDiff BoundedContinuousFunction

variable {K E V W : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local instance instNormedAddCommGroupContinuousMultilinearMapRealFin_SmoothTimeFieldLinear (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFin_SmoothTimeFieldLinear (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
local instance instNormedAddCommGroupContinuousMultilinearMapRealFin_1_SmoothTimeFieldLinear (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] W) := inferInstance
local instance instNormedSpaceRealContinuousMultilinearMapFin_1_SmoothTimeFieldLinear (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] W) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousMultilinearMapRealFin_SmoothTimeFieldLinear (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousMultilinearMapFin_SmoothTimeFieldLinear (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousMultilinearMapRealFin_1_SmoothTimeFieldLinear (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] W)) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousMultilinearMapFin_1_SmoothTimeFieldLinear (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] W)) := inferInstance

def map (L : V →L[ℝ] W) (A : SmoothTimeField K E V) : SmoothTimeField K E W where
  field := mapPath L A.field
  smooth t := L.contDiff.comp (A.smooth t)
  jet n := mapPath
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => E) V W L) (A.jet n)
  jet_eq n t x := by
    change L.compContinuousMultilinearMap (A.jet n t x) =
      iteratedFDeriv ℝ n (L ∘ (A.field t : E → V)) x
    rw [A.jet_eq]
    exact (L.iteratedFDeriv_comp_left (A.smooth t).contDiffAt (by simp)).symm

@[simp] theorem map_apply (L : V →L[ℝ] W) (A : SmoothTimeField K E V) (t : K) (x : E) :
    (A.map L).field t x = L (A.field t x) := rfl

@[simp] theorem map_jet_apply (L : V →L[ℝ] W) (A : SmoothTimeField K E V)
    (n : ℕ) (t : K) (x : E) :
    (A.map L).jet n t x = L.compContinuousMultilinearMap (A.jet n t x) := rfl

theorem map_jet_norm_le (L : V →L[ℝ] W) (A : SmoothTimeField K E V) (n : ℕ) :
    ‖(A.map L).jet n‖ ≤ ‖L‖ * ‖A.jet n‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg _))).2
  intro t
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (norm_nonneg L) (norm_nonneg _))).2
  intro x
  rw [map_jet_apply]
  exact (L.norm_compContinuousMultilinearMap_le (A.jet n t x)).trans
    (mul_le_mul_of_nonneg_left
      (((A.jet n t).norm_coe_le_norm x).trans ((A.jet n).norm_coe_le_norm t)) (norm_nonneg L))

end SmoothTimeField

namespace SmoothTimeField
open scoped ContDiff BoundedContinuousFunction

open Set

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T : ℝ} {hT : 0 ≤ T}

theorem TimeDerivative.map (L : V →L[ℝ] W)
    {A A₁ : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (h : TimeDerivative T hT A A₁) : TimeDerivative T hT (A.map L) (A₁.map L) := by
  intro t x
  exact L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) (h t x)

end SmoothTimeField
