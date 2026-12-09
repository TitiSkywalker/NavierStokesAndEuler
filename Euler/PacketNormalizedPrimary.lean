module

public import Euler.PacketCrossProduct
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
open Real

@[expose] public section

/-!
Differentiating the actual normalized ray and primary velocity.  The rates
are derived from the physical ODEs; no normalized-frame equation is assumed.
-/

noncomputable section


namespace EulerPacketNormalizedPrimary

open InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unit (x : E) : E := ‖x‖⁻¹ • x

theorem unit_norm {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀]
  exact norm_ne_zero_iff.2 hx

theorem unit_inner_self {x : E} (hx : x ≠ 0) : ⟪unit x, unit x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_norm hx]
  norm_num

theorem unit_inner_zero {x y : E} (hxy : ⟪x,y⟫_ℝ = 0) : ⟪unit x, unit y⟫_ℝ = 0 := by grind [unit, real_inner_smul_left, real_inner_smul_right, mul_zero]

theorem norm_hasDerivWithinAt {f} {f' : E} {t} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hft : f t ≠ 0) :
    HasDerivWithinAt (‖f ·‖) (⟪f t,f'⟫_ℝ / ‖f t‖) S t := by
  have hn := norm_ne_zero_iff.2 hft
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  rw [(show (fun s => sqrt (‖f s‖^2)) = (‖f ·‖) by
      funext s
      exact sqrt_sq (norm_nonneg _)), sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1
  field_simp

theorem unit_hasDerivWithinAt {f} {f' : E} {t} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hft : f t ≠ 0) :
    HasDerivWithinAt (fun s => unit (f s))
      (‖f t‖⁻¹ • f' - (⟪f t,f'⟫_ℝ / ‖f t‖^3) • f t) S t := by
  have h := ((norm_hasDerivWithinAt hf hft).inv (norm_ne_zero_iff.2 hft)).smul hf
  change HasDerivWithinAt (fun s => unit (f s))
    (‖f t‖⁻¹ • f' + (-(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2) • f t) S t at h
  rw [(show -(⟪f t,f'⟫_ℝ / ‖f t‖) / ‖f t‖^2 = -(⟪f t,f'⟫_ℝ / ‖f t‖^3) by field_simp)] at h
  simpa [neg_smul, sub_eq_add_neg] using h

variable [CompleteSpace E]

def rayRate (B : E →L[ℝ] E) (p : E) : E := -B.adjoint p + ⟪p,B p⟫_ℝ • p

def velocityRate (B : E →L[ℝ] E) (p q : E) : E :=
  -B q + (2*⟪p,B q⟫_ℝ) • p + ⟪q,B q⟫_ℝ • q

theorem normalized_ray_hasDerivWithinAt B {m : ℝ → E} {t} {S}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t) (hm0 : m t ≠ 0) :
    HasDerivWithinAt (fun s => unit (m s)) (rayRate B (unit (m t))) S t := by
  convert (unit_hasDerivWithinAt hm hm0) using 1
  unfold rayRate unit
  rw [inner_neg_right, adjoint_inner_right, real_inner_comm (m t) (B (m t))]
  simp [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    div_eq_mul_inv, neg_mul, smul_neg]
  module

omit [CompleteSpace E] in
theorem normalized_velocity_hasDerivWithinAt B
    {m v : ℝ → E} {t} {S}
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    HasDerivWithinAt (fun s => unit (v s)) (velocityRate B (unit (m t)) (unit (v t))) S t := by
  convert (unit_hasDerivWithinAt hv hv0) using 1
  unfold velocityRate unit
  simp [inner_add_right, inner_neg_right, real_inner_smul_right, ((real_inner_comm _ _).trans hmv : ⟪v t,m t⟫_ℝ = 0), mul_zero,
    add_zero, map_smul, real_inner_smul_left, smul_add, div_eq_mul_inv,
    neg_mul, neg_smul, smul_neg]
  module

end EulerPacketNormalizedPrimary
