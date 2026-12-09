module

public import Euler.PacketCofactorOperator
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Polynomial Gevrey bounds for the actual inverse, strain and curvature
recovered from a determinant-one deformation and its first two time jets. -/

noncomputable section

namespace EulerPacketCofactor

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerPacketPiola
  EulerOperatorGevreyCalculus EulerGevrey
open scoped ContDiff

local instance instNormedAddCommGroupEndSpace_PacketCofactorGevrey : NormedAddCommGroup EndSpace := inferInstance
local instance instNormedSpaceRealEndSpace_PacketCofactorGevrey : NormedSpace ℝ EndSpace := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdEndSpace_PacketCofactorGevrey : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdEndSpace_PacketCofactorGevrey : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdEndSpace_1_PacketCofactorGevrey : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdEndSpace_1_PacketCofactorGevrey : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem adjugate_contDiff (F : P → EndSpace) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => adjugate (F x)) :=
  (cofactorBilinear.contDiff.comp hF).clm_apply hF

theorem adjugate_bound F (hF : ContDiff ℝ ∞ F)
    R C (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n) n (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => adjugate (F y)) x‖ ≤ (9*C^2)*majorant R 0 n := by
  calc
    _ ≤ ‖cofactorBilinear‖*(∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
        ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) :=
      cofactorBilinear.norm_iteratedFDeriv_le_of_bilinear hF hF x (by simp)
    _ ≤ ‖cofactorBilinear‖*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa using (sequence_product_majorant R C C hR hC hC 0 0
          (‖iteratedFDeriv ℝ · F x‖) (‖iteratedFDeriv ℝ · F x‖)
          (fun k => by simpa [abs_norm] using hFb k x)
          (fun k => by simpa [abs_norm] using hFb k x) n)) : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*
      ‖iteratedFDeriv ℝ i F x‖*‖iteratedFDeriv ℝ (n-i) F x‖) ≤
      (3*C*C)*majorant R 0 n) (norm_nonneg _)
    _ ≤ 3*((3*C*C)*majorant R 0 n) :=
      mul_le_mul_of_nonneg_right cofactorBilinear_norm
        (mul_nonneg (by positivity) (majorant_nonneg R hR 0 n))
    _ = (9*C^2)*majorant R 0 n := by ring

theorem inverse_bound (F I : P → EndSpace) (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (hI : ∀ x v, I x (F x v) = v)
    R C (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n) n x :
    ‖iteratedFDeriv ℝ n I x‖ ≤ (9*C^2)*majorant R 0 n := by
  rw [(funext (fun x => inverse_eq_adjugate (F x) (I x) (hdet x) (hI x)) : I = fun x => adjugate (F x))]
  exact adjugate_bound F hF R C hR hC hFb n x

theorem strain_bound (F F₁ M : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₁ : ContDiff ℝ ∞ F₁)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₁ : ∀ x v, F₁ x v = M x (F x v))
    R C C₁ (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n)
    (hF₁b : ∀ n x, ‖iteratedFDeriv ℝ n F₁ x‖ ≤ C₁*majorant R 0 n)
    n x :
    ‖iteratedFDeriv ℝ n M x‖ ≤ (27*C^2*C₁)*majorant R 0 n := by
  rw [(show M = fun x => (F₁ x).comp (adjugate (F x)) by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      have hv : F x (adjugate (F x) v) = v :=
        congrArg (fun L => L v) (comp_adjugate (F x) (hdet x))
      change M x v = F₁ x (adjugate (F x) v)
      rw [h₁,hv])]
  exact (clm_comp_bound F₁ (fun y => adjugate (F y)) hF₁ (adjugate_contDiff F hF)
      R C₁ (9*C^2) hR hC₁ (by positivity) 0 0 hF₁b
      (adjugate_bound F hF R C hR hC hFb) n x).trans_eq (by rw [zero_add]; ring)

theorem curvature_bound (F F₂ H : P → EndSpace)
    (hF : ContDiff ℝ ∞ F) (hF₂ : ContDiff ℝ ∞ F₂)
    (hdet : ∀ x, (operatorMatrix (F x)).det = 1)
    (h₂ : ∀ x v, F₂ x v = -(H x (F x v)))
    R C C₂ (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hFb : ∀ n x, ‖iteratedFDeriv ℝ n F x‖ ≤ C*majorant R 0 n)
    (hF₂b : ∀ n x, ‖iteratedFDeriv ℝ n F₂ x‖ ≤ C₂*majorant R 0 n)
    n x :
    ‖iteratedFDeriv ℝ n H x‖ ≤ (27*C^2*C₂)*majorant R 0 n := by
  rw [(show H = fun x => -((F₂ x).comp (adjugate (F x))) by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      have hv : F x (adjugate (F x) v) = v :=
        congrArg (fun L => L v) (comp_adjugate (F x) (hdet x))
      change H x v = -(F₂ x (adjugate (F x) v))
      rw [h₂,hv,neg_neg])]
  exact (neg_bound (fun y => (F₂ y).comp (adjugate (F y))) R (3*C₂*(9*C^2)) 0
      (fun n x => by
        simpa using clm_comp_bound F₂ (fun y => adjugate (F y))
          hF₂ (adjugate_contDiff F hF) R C₂ (9*C^2) hR hC₂ (by positivity) 0 0 hF₂b
          (adjugate_bound F hF R C hR hC hFb) n x) n x).trans_eq (by ring)

end EulerPacketCofactor
