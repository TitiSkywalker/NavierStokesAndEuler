module

public import Euler.PacketPotentialNormalMap
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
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

@[expose] public section

/-! An inverse-free polynomial formula for the actual normal multiplier's time derivative. -/

noncomputable section

namespace EulerPacketCrossProduct

open ContinuousLinearMap InnerProductSpace EulerSmoothLimit

/-- Differentiate the normal functional using only itself and the normal's derivative column. -/
def normalTimeMap (N : Space →L[ℝ] ℝ) (Q₁ : ℝ →L[ℝ] Space) : Space →L[ℝ] ℝ :=
  (N.comp N.adjoint).comp Q₁.adjoint - (2 : ℝ) • (N.comp Q₁).comp N

/-- This polynomial coefficient is exactly the derivative of −cross(m)/|m|². -/
theorem normalTimeMap_potential m mt N (hm : m ≠ 0)
    (hN : ∀ v, N v = ⟪m,v⟫_ℝ / ‖m‖^2) :
    normalPotentialMap (normalTimeMap N (toSpanSingleton ℝ mt)) =
      potentialMultiplierDerivative m mt := by
  change -crossOperator ((normalTimeMap N (toSpanSingleton ℝ mt)).adjoint 1) = _
  rw [(show (normalTimeMap N (toSpanSingleton ℝ mt)).adjoint 1 =
   ((‖m‖^2)⁻¹) • mt - (2*⟪m,mt⟫_ℝ/(‖m‖^2)^2) • m by
      apply ext_inner_right ℝ
      intro v
      rw [adjoint_inner_left, Real.inner_apply, one_mul, (fun (m mt : Space) N (hm : m ≠ 0)
          (hN : ∀ v, N v = ⟪m,v⟫_ℝ / ‖m‖^2) v ↦ show normalTimeMap N (toSpanSingleton ℝ mt) v =
            ⟪mt,v⟫_ℝ / ‖m‖^2 - (2*⟪m,mt⟫_ℝ/(‖m‖^2)^2)*⟪m,v⟫_ℝ by
          simp only [normalTimeMap, sub_apply, smul_apply, comp_apply, adjoint_toSpanSingleton,
            innerSL_apply_apply, toSpanSingleton_apply]
          rw [(fun s ↦ show N.adjoint s = s • (((‖m‖^2)⁻¹) • m) by
              calc
                N.adjoint s = N.adjoint (s • (1 : ℝ)) := by simp
                _ = s • N.adjoint 1 := map_smul N.adjoint s 1
                _ = _ := by rw [normalVector_eq m N hN]), map_smul, map_smul, (show N m = 1 by rw [hN, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hm) : ‖m‖^2 ≠ 0)]), map_smul, hN mt, hN v]
          simp only [smul_eq_mul, mul_one]
          field_simp) m mt N hm hN]
      simp only [inner_sub_left, real_inner_smul_left]
      ring), map_sub, map_smul, map_smul, neg_sub]
  rfl

end EulerPacketCrossProduct
