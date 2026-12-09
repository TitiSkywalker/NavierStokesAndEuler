module

public import Euler.LpSupportedConstructedEvolution
public import Euler.PacketParentCoefficientBounds
public import Euler.SourceForwardCoefficient
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Subtype.Order
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.TransverseNormalResidual

@[expose] public section

/-! The constructed source coordinate propagator is an actual physical
tangent solution after multiplication by F R.  Consequently a physical
propagator estimate supplies H3 with only the explicit F and F⁻¹ factors,
preserving exactly the time-profile ratio. -/

noncomputable section

namespace EulerPacketSourcePropagator

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit
  EulerMeanCoefficients EulerTransversePacketProvider EulerSourceForwardCoefficient
  EulerLinearFundamentalExistence EulerLpSupportedConstructedEvolution
  EulerVolterraConvolution EulerTransverseGramInverse EulerTransverseNormalResidual
  EulerPacketCofactor EulerPacketPiola
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

local instance : NormedSpace ℝ U := inferInstance
local instance : NormedAddCommGroup Space := inferInstance
local instance : NormedSpace ℝ Space := inferInstance
local instance : NormedAddCommGroup (U →L[ℝ] Space) := inferInstance
local instance : NormedSpace ℝ (U →L[ℝ] Space) := inferInstance
local instance instNormedRingContinuousLinearMapRealId_euler_PacketSourcePropagator : NormedRing (U →L[ℝ] U) := inferInstance
local instance : NormedAlgebra ℝ (U →L[ℝ] U) := inferInstance
local instance instNormedRingBoundedContinuousFunctionSpaceContinuousLinearMapRealId_PacketSourcePropagator : NormedRing (Space →ᵇ U →L[ℝ] U) := inferInstance
local instance : NormedAlgebra ℝ (Space →ᵇ U →L[ℝ] U) := inferInstance

variable (D : Data U)

abbrev fundamental := fundamentalPath D.T D.T_pos.le
  (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)

def propagator (t s : Icc (0 : ℝ) D.T) (x : Space) : U →L[ℝ] U :=
  ((fundamental D).forward t x).comp ((fundamental D).backward s x)

def coordinate (s : Icc (0 : ℝ) D.T) (x : Space) (v : U) (t : ℝ) : U :=
  extendPath D.T D.T_pos.le (fundamental D).forward t x ((fundamental D).backward s x v)

def physical (s : Icc (0 : ℝ) D.T) (x : Space) (v : U) (t : ℝ) : Space :=
  extendPath D.T D.T_pos.le D.frame.field t x (coordinate D s x v t)

def physicalRhs (t : Icc (0 : ℝ) D.T) (x w : Space) : Space :=
  -(D.M.field t x) w+
    (2*⟪D.normal.field t x,(D.M.field t x) w⟫_ℝ/‖D.normal.field t x‖^2) • D.normal.field t x

@[simp] theorem coordinate_at (s t : Icc (0 : ℝ) D.T) x v :
    coordinate D s x v t = propagator D t s x v := by
  simp [coordinate,propagator,extendPath,projIcc_of_mem D.T_pos.le t.property,comp_apply]

@[simp] theorem physical_at (s t : Icc (0 : ℝ) D.T) x v :
    physical D s x v t = D.frame.field t x (propagator D t s x v) := by
  simp [physical,coordinate_at,extendPath,projIcc_of_mem D.T_pos.le t.property]

@[simp] theorem propagator_self s x v :
    propagator D s s x v = v := (congrArg (fun A => A x v) ((fundamental D).forward_backward s))

theorem physical_tangent s t x v :
    ⟪D.normal.field t x,physical D s x v t⟫_ℝ = 0 := by grind [physical_at, D.frame_tangent]

theorem physical_hasDerivWithinAt s t x v :
    HasDerivWithinAt (physical D s x v) (physicalRhs D t x (physical D s x v t))
      (Icc (0 : ℝ) D.T) t := by
  let a := coordinate D s x v t
  let b := sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x a
  have hb := physical_velocity_balance (D.frame.field t x) (D.frameDerivative.field t x)
    (D.M.field t x) (D.normal.field t x) (show D.normal.field t x ≠ 0 by
        intro hz
        have hn := D.normal_lower t x
        rw [hz,norm_zero,zero_pow (by omega : 2 ≠ 0)] at hn
        exact (not_le_of_gt D.normalLower_pos) hn) (D.frame_tangent t x) (D.frame_range t x)
    (D.frame_strain t x) a b 0 (show gram (D.frame.field t x) b =
      (D.frame.field t x).adjoint (0-(2 : ℝ) • D.frameDerivative.field t x a) by
        change gram (D.frame.field t x) ((-2 : ℝ) •
          gramInverse (D.frame.field t x) D.frameLower D.frameLower_pos (D.frame_lower t x)
            ((D.frame.field t x).adjoint (D.frameDerivative.field t x a))) = _
        simp only [map_smul, gram_inverse_apply, map_sub, map_zero]
        module)
  apply (show HasDerivWithinAt (physical D s x v)
      (D.frameDerivative.field t x a+D.frame.field t x b) (Icc (0 : ℝ) D.T) t by
       have hp := (D.frame_derivative t t.property x).clm_apply ((show HasDerivWithinAt (coordinate D s x v)
       (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower t x
       (coordinate D s x v t)) (Icc (0 : ℝ) D.T) t by
           have ha := (fundamental_pointwise_derivative D.T D.T_pos.le
               (sourceGenerator D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower)
               t t.property x).clm_apply (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) D.T)
             ((fundamental D).backward s x v))
           simp only [extendPath,map_zero,add_zero,comp_apply] at ha
           convert ha using 1
           · rfl
           · simp only [coordinate,extendPath,projIcc_of_mem D.T_pos.le t.property]))
       simp only [extendPath,projIcc_of_mem D.T_pos.le t.property] at hp
       convert hp using 1 <;> rfl).congr_deriv
  rw [physicalRhs,(show physical D s x v t = D.frame.field t x a by simp only [physical,extendPath,projIcc_of_mem D.T_pos.le t.property,a])]
  simp only [inner_zero_right,zero_sub,neg_div] at hb
  linear_combination (norm := module) hb

/-- A physical growth assertion is tested only on genuine solutions of
the literal tangent ODE, with the actual transported normal. -/
def PhysicalGrowth (S : Set Space) (g : Icc (0 : ℝ) D.T → ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ w : ℝ → Space,
    (∀ t, HasDerivWithinAt w (physicalRhs D t x (w t)) (Icc (0 : ℝ) D.T) t) →
    ⟪D.normal.field ⟨0,le_rfl,D.T_pos.le⟩ x,w 0⟫_ℝ = 0 →
    ∀ t s : Icc (0 : ℝ) D.T, s ≤ t → ‖w t‖ ≤ C*g t/g s*‖w s‖

/-- Coordinate norms cost precisely the inverse deformation at the final
time and deformation at the initial time.  No extremum of g is used. -/
theorem propagator_bound_of_physical S
    g (hg : ∀ t, 0 < g t)
    C F I (hC : 0 ≤ C) (hF : 0 ≤ F) (hI : 0 ≤ I)
    (hphysical : PhysicalGrowth D S g C)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    (hinverse : ∀ t x, x ∈ S → ‖D.FInv.field t x‖ ≤ I)
    t s (hst : s ≤ t) x (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (I*C*F)*g t/g s := by
  apply (propagator D t s x).opNorm_le_bound
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hI hC) hF) (hg t).le) (hg s).le)
  intro v
  calc
    _ ≤ I*‖physical D s x v t‖ := (show ‖propagator D t s x v‖ ≤ I*‖physical D s x v t‖ by
        calc
          _ = ‖(D.R (propagator D t s x v) : Space)‖ := (D.R.norm_map _).symm
          _ = ‖D.FInv.field t x (physical D s x v t)‖ := by
            rw [physical_at]
            exact (congrArg norm (D.inverse_left t x (D.R (propagator D t s x v) : Space))).symm
          _ ≤ ‖D.FInv.field t x‖*‖physical D s x v t‖ := (D.FInv.field t x).le_opNorm _
          _ ≤ I*‖physical D s x v t‖ := mul_le_mul_of_nonneg_right (hinverse t x hx) (norm_nonneg _))
    _ ≤ I*(C*g t/g s*‖physical D s x v s‖) := mul_le_mul_of_nonneg_left (hphysical x hx (physical D s x v) (physical_hasDerivWithinAt D s · x v)
        (physical_tangent D s ⟨0,le_rfl,D.T_pos.le⟩ x v) t s hst) hI
    _ ≤ I*(C*g t/g s*(F*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show ‖physical D s x v s‖ ≤ F*‖v‖ by
          rw [physical_at,propagator_self]
          change ‖D.F.field s x (D.R v : Space)‖ ≤ _
          exact ((D.F.field s x).le_opNorm _).trans
            ((mul_le_mul_of_nonneg_right (hframe s x hx) (norm_nonneg (D.R v : Space))).trans_eq
              (congrArg (F*·) (D.R.norm_map v : ‖(D.R v : Space)‖ = ‖v‖)))) (div_nonneg (mul_nonneg hC (hg t).le) (hg s).le : 0 ≤ C*g t/g s)) hI
    _ = ((I*C*F)*g t/g s)*‖v‖ := by ring

/-- For det F=1, the inverse factor is a proved cofactor bound.  Thus the
physical propagator constant C becomes the polynomial 3 F³ C in H3. -/
theorem propagator_bound_of_deformation S
    g (hg : ∀ t, 0 < g t)
    C F (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hphysical : PhysicalGrowth D S g C)
    (hdet : ∀ t x, x ∈ S → (operatorMatrix (D.F.field t x)).det = 1)
    (hframe : ∀ t x, x ∈ S → ‖D.F.field t x‖ ≤ F)
    t s (hst : s ≤ t) x (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ (3*F^3*C)*g t/g s := by
  convert (propagator_bound_of_physical D S g hg C F (3*F^2) hC hF (by positivity)
      hphysical hframe (fun r y hy ↦ show ‖D.FInv.field r y‖ ≤ 3*F^2 by
          rw [inverse_eq_adjugate (D.F.field r y) (D.FInv.field r y) (hdet r y hy) (D.inverse_left r y)]
          exact (adjugate_norm _).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hframe r y hy) 2) (by norm_num))) t s hst x hx) using 1
  ring

end EulerPacketSourcePropagator
