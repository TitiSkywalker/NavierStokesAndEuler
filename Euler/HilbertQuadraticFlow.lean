module

public import Euler.BoundedLipschitzFlow
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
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
public import Mathlib.Analysis.InnerProductSpace.Calculus
open Real

@[expose] public section

/-! A bounded quadratic vector field whose radial energy vanishes has
a genuine global flow on a real Hilbert space. Radial normalization
first gives a globally Lipschitz equation; its conserved norm then
removes the normalization by a constant rescaling of time. -/

noncomputable section

namespace EulerHilbertQuadraticFlow

open Filter ContinuousLinearMap InnerProductSpace
open scoped Topology

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radial (x : E) : E := (1+‖x‖)⁻¹ • x

theorem radial_norm (x : E) : ‖radial x‖ ≤ 1 := by grind [radial, norm_smul, ← div_eq_inv_mul, norm_of_nonneg, inv_nonneg, div_le_one, norm_nonneg]

theorem radial_sub_norm (x y : E) : ‖radial x-radial y‖ ≤ 2*‖x-y‖ := by
  have hx : 0 < 1+‖x‖ := by positivity
  have hy : 0 < 1+‖y‖ := by positivity
  have ha : 0 ≤ (1+‖x‖)⁻¹ := (inv_pos.2 hx).le
  have ha1 : (1+‖x‖)⁻¹ ≤ 1 := (inv_le_one₀ hx).2 (by linarith [norm_nonneg x])
  rw [(show radial x-radial y = (1+‖x‖)⁻¹ • (x-y)+
      ((1+‖x‖)⁻¹*(‖y‖-‖x‖)) • radial y by
      calc
        _ = (1+‖x‖)⁻¹ • (x-y)+((1+‖x‖)⁻¹-(1+‖y‖)⁻¹) • y := by
          dsimp [radial]
          module
        _ = _ := by rw [(show (1+‖x‖)⁻¹-(1+‖y‖)⁻¹ =
      ((1+‖x‖)⁻¹*(‖y‖-‖x‖))*(1+‖y‖)⁻¹ by
            field_simp
            ring),radial,smul_smul])]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_of_nonneg ha,norm_mul,
    norm_of_nonneg ha,norm_eq_abs]
  have h1 : (1+‖x‖)⁻¹*‖x-y‖ ≤ ‖x-y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) ha1
  have h2 : ((1+‖x‖)⁻¹*|‖y‖-‖x‖|)*‖radial y‖ ≤ ‖x-y‖ := by
    calc
      _ ≤ ((1+‖x‖)⁻¹*‖x-y‖)*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (show |‖y‖-‖x‖| ≤ ‖x-y‖ by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) ha) (radial_norm y)
          (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))
      _ ≤ _ := by simpa [mul_one] using h1
  linarith

def normalized (B : E →L[ℝ] E →L[ℝ] E) (x : E) : E := B (radial x) (radial x)

theorem normalized_lipschitz (B : E →L[ℝ] E →L[ℝ] E) :
    LipschitzWith (4*‖B‖₊) (normalized B) := by
  apply lipschitzWith_iff_norm_sub_le.2
  intro x y
  rw [(show normalized B x-normalized B y =
      B (radial x-radial y) (radial x)+B (radial y) (radial x-radial y) by
      simp [map_sub,sub_apply]
      abel)]
  apply (norm_add_le _ _).trans
  exact (add_le_add (show ‖B (radial x-radial y) (radial x)‖ ≤ ‖B‖*(2*‖x-y‖) by
      apply (le_opNorm₂ B _ _).trans
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (radial_sub_norm x y) (norm_nonneg B))
        (radial_norm x) (norm_nonneg _) (by positivity)).trans_eq (by ring)) (show ‖B (radial y) (radial x-radial y)‖ ≤ ‖B‖*(2*‖x-y‖) by
      apply (le_opNorm₂ B _ _).trans
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (radial_norm y) (norm_nonneg B))
        (radial_sub_norm x y) (norm_nonneg _) (by positivity)).trans_eq (by ring))).trans_eq (by simp [NNReal.coe_mul,NNReal.coe_ofNat,coe_nnnorm]; ring)

theorem normalized_eq B (x : E) :
    normalized B x=((1+‖x‖)⁻¹)^2 • B x x := by simp [normalized, radial, map_smul, smul_apply, smul_smul, pow_two]

end Normed

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_global_quadratic (B : E →L[ℝ] E →L[ℝ] E)
    (hB : ∀ x, ⟪x,B x x⟫_ℝ=0) x :
    ∃ u : ℝ → E, u 0=x ∧ (∀ t, HasDerivAt u (B (u t) (u t)) t) ∧
      ∀ t, ‖u t‖=‖x‖ := by
  have hc : Continuous (Function.uncurry (fun _t : ℝ => normalized B)) :=
    (normalized_lipschitz B).continuous.comp continuous_snd
  obtain ⟨v,hv0,hv⟩ := EulerPacketExistence.exists_global_solution hc
    (fun _t => normalized_lipschitz B) x
  have hd (t : ℝ) : HasDerivAt (‖v ·‖^2) 0 t := by
    simpa [normalized_eq,real_inner_smul_right,hB,mul_zero] using ((hv t).norm_sq)
  have hn (t : ℝ) : ‖v t‖=‖x‖ := by
    have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hv0] at he
    nlinarith only [norm_nonneg (v t), norm_nonneg x, hB, hv0, hv, hd, he]
  let c := (1+‖x‖)^2
  refine ⟨fun t => v (c*t),by simpa [mul_zero] using hv0,?_,fun t => hn (c*t)⟩
  intro t
  simpa [(show c • normalized B (v (c*t))=B (v (c*t)) (v (c*t)) by
      rw [normalized_eq,hn,smul_smul]
      rw [(show c*((1+‖x‖)⁻¹)^2=1 by
          dsimp [c]
          field_simp),one_smul]),Function.comp_def] using ((hv (c*t)).scomp t (show HasDerivAt (fun r => c*r) c t by simpa [id_eq,mul_one] using (hasDerivAt_id t).const_mul c))

end Hilbert
end EulerHilbertQuadraticFlow
