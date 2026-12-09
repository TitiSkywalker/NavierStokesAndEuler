module

public import Euler.PacketCofactorOperator
public import Euler.SmoothTimeFieldOrdinary
public import Euler.SmoothTimeFieldPrecomp
public import Euler.SmoothTimeFieldTimeJets
public import Euler.SmoothTimeFieldAlgebra
public import Euler.SmoothTimeFieldBilinear
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SizeOf
public import Init.Tactics
public import Euler.BoundedCoefficientSmooth
open SmoothTimeField

@[expose] public section

/-! The packet coefficients are constructed from the actual parent
particle-map displacement and its two time derivatives. The inverse is
the polynomial cofactor, and the strain and Jacobi curvature are their
literal products; no separate inverse or coefficient evolution is assumed. -/

noncomputable section

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerMeanCoefficients EulerPacketCofactor
  EulerPacketPiola
open scoped ContDiff BoundedContinuousFunction

structure Parent where
  T : ℝ
  T_pos : 0 < T
  ell : ℝ
  ell_pos : 0 < ell
  ell_le_one : ell ≤ 1
  displacement : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  velocity : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  acceleration : SmoothTimeField (Icc (0 : ℝ) T) Space Space
  displacement_time : TimeDerivative T T_pos.le displacement velocity
  velocity_time : TimeDerivative T T_pos.le velocity acceleration
  initial : ∀ x, displacement.field ⟨0,le_rfl,T_pos.le⟩ x=0
  determinant : ∀ (t : Icc (0 : ℝ) T) x,
    (operatorMatrix (ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (displacement.field t : Space → Space) (ell • x))).det=1

namespace Parent

variable (G : Parent)

def zeroTime : Icc (0 : ℝ) G.T := ⟨0,le_rfl,G.T_pos.le⟩

def frame : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  (constant (ContinuousLinearMap.id ℝ Space)).add
    (G.displacement.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space))

def first : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  G.velocity.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)

def second : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  G.acceleration.derivative.precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)

def inverse : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  bilinear cofactorBilinear G.frame G.frame

def strain : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  bilinear (compL ℝ Space Space Space) G.first G.inverse

def curvature : SmoothTimeField (Icc (0 : ℝ) G.T) Space EndSpace :=
  (bilinear (compL ℝ Space Space Space) G.second G.inverse).map
    (-ContinuousLinearMap.id ℝ EndSpace)

@[simp] theorem frame_apply t x :
    G.frame.field t x = ContinuousLinearMap.id ℝ Space+
      fderiv ℝ (G.displacement.field t : Space → Space) (G.ell • x) := by
  change ContinuousLinearMap.id ℝ Space+G.displacement.derivativeField t (G.ell • x) = _
  rw [derivativeField_eq]

@[simp] theorem first_apply t x :
    G.first.field t x = fderiv ℝ (G.velocity.field t : Space → Space) (G.ell • x) :=
  G.velocity.derivativeField_eq t (G.ell • x)

@[simp] theorem second_apply t x :
    G.second.field t x = fderiv ℝ (G.acceleration.field t : Space → Space) (G.ell • x) :=
  G.acceleration.derivativeField_eq t (G.ell • x)

@[simp] theorem inverse_apply t x :
    G.inverse.field t x = adjugate (G.frame.field t x) := rfl

@[simp] theorem strain_apply t x :
    G.strain.field t x = (G.first.field t x).comp (G.inverse.field t x) := rfl

@[simp] theorem curvature_apply t x :
    G.curvature.field t x = -((G.second.field t x).comp (G.inverse.field t x)) := rfl

theorem frame_det t x : (operatorMatrix (G.frame.field t x)).det=1 := by
  rw [G.frame_apply]
  exact G.determinant t x

theorem inverse_left t x v :
    G.inverse.field t x (G.frame.field t x v)=v :=
  congrArg (fun A => A v) (adjugate_comp (G.frame.field t x) (G.frame_det t x))

theorem inverse_right t x v :
    G.frame.field t x (G.inverse.field t x v)=v :=
  congrArg (fun A => A v) (comp_adjugate (G.frame.field t x) (G.frame_det t x))

theorem frame_time : TimeDerivative G.T G.T_pos.le G.frame G.first := by
  intro t x
  exact (((TimeDerivative.derivative G.T G.T_pos.le
      G.displacement G.velocity G.displacement_time).precompLinear (G.ell • ContinuousLinearMap.id ℝ Space)) t x).const_add (ContinuousLinearMap.id ℝ Space)

theorem first_time : TimeDerivative G.T G.T_pos.le G.first G.second :=
  (TimeDerivative.derivative G.T G.T_pos.le G.velocity G.acceleration G.velocity_time).precompLinear
    (G.ell • ContinuousLinearMap.id ℝ Space)

theorem frame_initial x : G.frame.field G.zeroTime x = ContinuousLinearMap.id ℝ Space := by
  rw [G.frame_apply]
  rw [(funext G.initial : (G.displacement.field G.zeroTime : Space → Space) = fun _ => 0),((hasFDerivAt_const (0 : Space) (G.ell • x)).fderiv : fderiv ℝ (fun _ => (0 : Space)) (G.ell • x) = 0),add_zero]

theorem inverse_initial x v : G.inverse.field G.zeroTime x v=v := by
  have h := G.inverse_left G.zeroTime x v
  rwa [G.frame_initial,id_apply] at h

theorem strain_equation t x v :
    G.first.field t x v = G.strain.field t x (G.frame.field t x v) := by
  rw [G.strain_apply,comp_apply,G.inverse_left]

theorem second_equation t x v :
    G.second.field t x v = -(G.curvature.field t x (G.frame.field t x v)) := by
  rw [G.curvature_apply,neg_apply,comp_apply,G.inverse_left,neg_neg]

def initialStrain : BoundedSmoothField EndSpace where
  field := G.first.field G.zeroTime
  smooth := G.first.smooth G.zeroTime
  bounded n := ⟨‖G.first.jet n G.zeroTime‖,fun x => by
    rw [← G.first.jet_eq]
    exact (G.first.jet n G.zeroTime).norm_coe_le_norm x⟩

@[simp] theorem initialStrain_apply x :
    G.initialStrain.field x = G.first.field G.zeroTime x := rfl

end Parent
end EulerParentPacketFrames
