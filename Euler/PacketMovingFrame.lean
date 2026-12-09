module

public import Euler.PacketNormalizedPrimary
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
The oriented orthonormal frame built from the actual normalized primary.
Its angular-velocity entries are derived from the physical ODEs and agree
with the `frameSkew` matrix used in the source propagation estimates.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketCrossProduct EulerPacketNormalizedPrimary
  InnerProductSpace ContinuousLinearMap Matrix WithLp

def crossBilinear : Space →L[ℝ] Space →L[ℝ] Space :=
  ({ toFun := crossLeft
     map_add' a b := by
       apply ContinuousLinearMap.ext
       intro x
       simp [crossLeft_apply, cross, map_add]
     map_smul' r a := by
       apply ContinuousLinearMap.ext
       intro x
       simp [crossLeft_apply, cross, map_smul] } : Space →ₗ[ℝ] (Space →L[ℝ] Space)).mkContinuous 1
    (fun a => by
      change ‖crossLeft a‖ ≤ 1*‖a‖
      simpa [one_mul] using crossLeft_norm_le a)

theorem inner_cross_first p q : ⟪p,cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_self_cross (ofLp p) (ofLp q)

theorem inner_cross_second p q : ⟪q,cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_cross_self (ofLp p) (ofLp q)

theorem inner_cross_cross p q r s :
    ⟪cross p q,cross r s⟫_ℝ = ⟪p,r⟫_ℝ*⟪q,s⟫_ℝ - ⟪p,s⟫_ℝ*⟪q,r⟫_ℝ := by
  simp [← dot_eq_inner]
  exact cross_dot_cross (ofLp p) (ofLp q) (ofLp r) (ofLp s)

def frame (p q : Space) : Fin 3 → Space := ![p, q, cross p q]

def frameRate (B : Space →L[ℝ] Space) (p q : Space) : Fin 3 → Space :=
  ![rayRate B p, velocityRate B p q,
    cross (rayRate B p) q + cross p (velocityRate B p q)]

def frameMatrix (B : Space →L[ℝ] Space) (p q : Space) (i j : Fin 3) : ℝ :=
  ⟪frame p q i, B (frame p q j)⟫_ℝ

theorem frame_orthonormal p q
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    Orthonormal ℝ (frame p q) := by
  have hqp : ⟪q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  apply orthonormal_iff_ite.2
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [frame]
  · exact hp
  · exact hpq
  · exact inner_cross_first p q
  · exact hqp
  · exact hq
  · exact inner_cross_second p q
  · simp [real_inner_comm, inner_cross_first]
  · simp [real_inner_comm, inner_cross_second]
  · grind [inner_cross_cross]

def frameBasis (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk (frame_orthonormal p q hp hq hpq)
    ((frame_orthonormal p q hp hq hpq).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [Space])).ge

theorem frameBasis_apply p q
    hp hq hpq i :
    frameBasis p q hp hq hpq i = frame p q i := by simp [frameBasis, OrthonormalBasis.coe_mk]

/-- All nine entries of the actual frame rate, including their signs. -/
theorem frameRate_skew B p q
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    ∀ i j, ⟪frame p q i, frameRate B p q j⟫_ℝ =
      EulerPacketRay.frameSkew (frameMatrix B p q) i j := by
  let n := cross p q
  have hqp : ⟪q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hnp : ⟪n,p⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross_first p q : ⟪p,n⟫_ℝ = 0)
  have hpp : ⟪p,rayRate B p⟫_ℝ = 0 := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hp, mul_one]
    rw [real_inner_comm p (B p)]
    ring
  have hA : ⟪n,rayRate B p⟫_ℝ = -⟪p,B n⟫_ℝ := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hnp, mul_zero, add_zero]
    rw [real_inner_comm p (B n)]
  have hqq : ⟪q,velocityRate B p q⟫_ℝ = 0 := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hq, hqp, mul_one, mul_zero]
    ring
  have hB : ⟪n,velocityRate B p q⟫_ℝ = -⟪n,B q⟫_ℝ := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hnp, ((real_inner_comm _ _).trans (inner_cross_second p q : ⟪q,n⟫_ℝ = 0) : ⟪n,q⟫_ℝ = 0), mul_zero, add_zero]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [frame, frameRate, frameMatrix]
  · exact hpp
  · exact (show ⟪p,velocityRate B p q⟫_ℝ = ⟪p,B q⟫_ℝ by
            simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
              hp, hpq, mul_one, mul_zero]
            ring)
  · exact (show ⟪p,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪p,B n⟫_ℝ by
            rw [inner_add_right, inner_cross_first, add_zero, (fun (p q r : Space) ↦ show ⟪p,cross q r⟫_ℝ = -⟪q,cross p r⟫_ℝ by
                simp only [← dot_eq_inner, cross]
                rw [triple_product_permutation, ← cross_anticomm (ofLp p) (ofLp r), dotProduct_neg])]
            rw [real_inner_comm n (rayRate B p), hA, neg_neg])
  · exact (show ⟪q,rayRate B p⟫_ℝ = -⟪p,B q⟫_ℝ by
            simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
              adjoint_inner_right, hqp, mul_zero, add_zero]
            rw [real_inner_comm p (B q)])
  · exact hqq
  · exact (show ⟪q,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪n,B q⟫_ℝ by
            rw [inner_add_right, inner_cross_second, zero_add, (fun (p q r : Space) ↦ show ⟪p,cross q r⟫_ℝ = -⟪r,cross q p⟫_ℝ by
                simp only [← dot_eq_inner, cross]
                rw [triple_product_permutation, triple_product_permutation (ofLp q) (ofLp r) (ofLp p),
                  ← cross_anticomm (ofLp q) (ofLp p), dotProduct_neg])]
            rw [real_inner_comm n (velocityRate B p q), hB, neg_neg])
  · exact hA
  · exact hB
  · exact (show ⟪n,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = 0 by
            change ⟪cross p q,cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = _
            rw [inner_add_right, inner_cross_cross, inner_cross_cross, hpp, hqq, hpq, hqp]
            ring)

def normalizedFrame (m v : ℝ → Space) (t : ℝ) : Fin 3 → Space := frame (unit (m t)) (unit (v t))

theorem normalizedFrame_hasDerivWithinAt B
    {m v} {t} {S}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) i :
    HasDerivWithinAt (normalizedFrame m v · i)
      (frameRate B (unit (m t)) (unit (v t)) i) S t := by
  have hp := normalized_ray_hasDerivWithinAt B hm hm0
  have hq := normalized_velocity_hasDerivWithinAt B hv hv0 hmv
  fin_cases i
  · exact hp
  · exact hq
  · exact (fun {p q : ℝ → Space} {p' q' : Space} {t : ℝ} {S : Set ℝ}
      (hp : HasDerivWithinAt p p' S t) (hq : HasDerivWithinAt q q' S t) ↦ show HasDerivWithinAt (fun s => cross (p s) (q s)) (cross p' (q t) + cross (p t) q') S t by
      have crossBilinear_apply (a b : Space) : crossBilinear a b = cross a b := rfl
      simpa [Function.comp_def, crossBilinear_apply] using ((crossBilinear.hasFDerivAt.comp_hasDerivWithinAt t hp).clm_apply hq)) hp hq

end EulerPacketMovingFrame
