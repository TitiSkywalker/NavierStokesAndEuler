module

public import Euler.BoundedInverseGevrey
public import Euler.GevreyFixedShift
public import Euler.TimeLpGramGevrey
public import Euler.BoundedFieldGramInverse
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Actual factorial estimates for the uniformly bounded space-time Gram inverse. -/

noncomputable section

namespace EulerBoundedFieldGramInverse

open ContinuousLinearMap EulerBoundedFieldCalculus EulerTransverseGramInverse
  EulerOperatorGevreyCalculus EulerGevrey EulerTimeLpGramGevrey
open scoped BoundedContinuousFunction ContDiff

variable {α K P U E : Type*} [TopologicalSpace α] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance instNormedAddCommGroupContinuousLinearMapRealId_euler_BoundedFieldGramGevrey : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_euler_BoundedFieldGramGevrey : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealId_euler_1_BoundedFieldGramGevrey : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_euler_1_BoundedFieldGramGevrey : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
local instance : NormedAddCommGroup (U →L[ℝ] U) := inferInstance
local instance : NormedSpace ℝ (U →L[ℝ] U) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousLinearMapRealId_euler_BoundedFieldGramGevrey : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousLinearMapId_euler_BoundedFieldGramGevrey : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupBoundedContinuousFunctionContinuousLinearMapRealId_euler_1_BoundedFieldGramGevrey : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
local instance instNormedSpaceRealBoundedContinuousFunctionContinuousLinearMapId_euler_1_BoundedFieldGramGevrey : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] U) := inferInstance
local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] U) := inferInstance
local instance instNormedAddCommGroupContinuousMapBoundedContinuousFunctionContinuousLinearMapRealId_euler_BoundedFieldGramGevrey : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
local instance instNormedSpaceRealContinuousMapBoundedContinuousFunctionContinuousLinearMapId_euler_BoundedFieldGramGevrey : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
local instance instNormedAddCommGroupContinuousMapBoundedContinuousFunctionContinuousLinearMapRealId_euler_1_BoundedFieldGramGevrey : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
local instance instNormedSpaceRealContinuousMapBoundedContinuousFunctionContinuousLinearMapId_euler_1_BoundedFieldGramGevrey : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- The actual Gram field has the sharp fixed factorial product bound. -/
theorem gramPath_bound (Q : P → C(K,α →ᵇ U →L[ℝ] E)) (hQ : ContDiff ℝ ∞ Q)
    R C (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant R 0 n) n x :
    ‖iteratedFDeriv ℝ n (fun y => gramPath (Q y)) x‖ ≤ (3*C^2)*majorant R 0 n := by
  have he : 3*C*C = 3*C^2 := by ring
  have hA : (fun y => gramPath (Q y)) = (fun y => pathCompositionMap (pathAdjointMap (Q y)) (Q y)) := by apply (rfl)
  exact (congrArg (fun g => ‖iteratedFDeriv ℝ n g x‖) hA).trans_le
    (by simpa [Nat.add_zero,he] using (pathComposition_bound (fun y => pathAdjointMap (Q y)) Q ((pathAdjointMap (α := α) (K := K) (U := U) (E := E)).contDiff.comp hQ) hQ
        R C C hR hC hC 0 0 (contraction_bound (pathAdjointMap (α := α) (K := K) (U := U) (E := E))
            pathAdjointMap_norm Q hQ R C hR hC 0 hbQ) hbQ n x))

theorem cost_bounds c C (hc : 0 < c) :
    1 ≤ gramCost c C 1 ∧ c⁻¹*(3*C^2) ≤ gramCost c C 1 ∧ c⁻¹ ≤ gramCost c C 1 := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  unfold gramCost
  constructor
  · have h : 0 ≤ c⁻¹*(3*C^2+1+1) := by positivity
    linarith
  · constructor
    · linarith [sq_nonneg C]
    · nlinarith [sq_nonneg C]

local instance : NormedAddCommGroup C(K,α →ᵇ U →L[ℝ] U) := inferInstance
local instance : NormedSpace ℝ C(K,α →ᵇ U →L[ℝ] U) := inferInstance
local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] U) →L[ℝ] C(K,α →ᵇ U →L[ℝ] U)) := inferInstance
local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] U) →L[ℝ] C(K,α →ᵇ U →L[ℝ] U)) := inferInstance

/-- A fixed coefficient radius absorbs the one inverse shift once, before recursive solves. -/
theorem inversePath_coefficient_bound (Q : P → C(K,α →ᵇ U →L[ℝ] E))
    c hc (hLower : ∀ y t x v, c*‖v‖^2 ≤ ‖Q y t x v‖^2)
    (hQ : ContDiff ℝ ∞ Q) Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C*majorant Rc 0 n)
    R (hR0 : 0 ≤ R) (hR : 2*gramCost c C 1*(Rc+1) ≤ R) n x :
    ‖iteratedFDeriv ℝ n (fun y => inversePath c hc (Q y) (hLower y)) x‖ ≤ R*majorant (4*R) 0 n := by
  exact ((show ‖iteratedFDeriv ℝ n (fun y => inversePath c hc (Q y) (hLower y)) x‖ ≤ majorant R 1 n by
      let B := fun y => gramPath (Q y)
      let V := fun y => inversePath c hc (Q y) (hLower y)
      let M := pathCompositionMap (α := α) (K := K) (U := U) (E := U) (F := U)
      let A := fun y => M (B y)
      let I := fun y => M (V y)
      let onePath : C(K,α →ᵇ U →L[ℝ] U) :=
        ⟨fun _ => BoundedContinuousFunction.const α (ContinuousLinearMap.id ℝ U),continuous_const⟩
      have hB : ContDiff ℝ ∞ B := gramPath_contDiff Q hQ
      obtain ⟨hM,hMC,hMD⟩ := cost_bounds c C hc
      exact EulerBoundedInverseGevrey.solution_gevrey A V (fun _ => onePath) (M.contDiff.comp hB : ContDiff ℝ ∞ A) (inversePath_contDiff c hc Q hLower hQ : ContDiff ℝ ∞ V) contDiff_const
        (fun y ↦ show A y (V y) = onePath by
            apply ContinuousMap.ext
            intro t
            apply BoundedContinuousFunction.ext
            intro z
            apply ext
            intro v
            exact gram_inverse_apply (Q y t z) c hc (hLower y t z) v) I (fun y p ↦ show I y (A y p) = p by
            apply ContinuousMap.ext
            intro t
            apply BoundedContinuousFunction.ext
            intro z
            apply ext
            intro v
            exact inverse_gram_apply (Q y t z) c hc (hLower y t z) (p t z v)) c⁻¹ (3*C^2) 1 (gramCost c C 1) Rc R (by positivity) zero_le_one hM hMC
        (by simpa [mul_one] using hMD) hRc hR (fun y ↦ show ‖I y‖ ≤ c⁻¹ by
            exact (((M.le_opNorm (V y)).trans
                (mul_le_mul_of_nonneg_right pathCompositionMap_norm (norm_nonneg (V y)))).trans_eq (one_mul _)).trans (inversePath_norm c hc (Q y) (hLower y))) (fun j y ↦ show ‖iteratedFDeriv ℝ (j+1) A y‖ ≤
          (3*C^2)*(Rc^(j+1)*((j+1).factorial : ℝ)^2) by simpa [majorant,Nat.add_zero] using (contraction_bound M pathCompositionMap_norm B hB Rc (3*C^2) hRc
              (by positivity) 0 (gramPath_bound Q hQ Rc C hRc hC hbQ)) (j+1) y) 0
        (const_bound onePath R 1 (show 0 ≤ R by nlinarith) (show ‖onePath‖ ≤ 1 by
            apply (ContinuousMap.norm_le _ zero_le_one).2
            intro t
            apply (BoundedContinuousFunction.norm_le zero_le_one).2
            intro z
            exact norm_id_le)) n x)).trans
    (majorant_one_le_radius_four R hR0 n)

end EulerBoundedFieldGramInverse
