module
public import Euler.PacketGraphHessian
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The leading angular pressure force gives its actual rank-one Hessian.
Only first slow derivatives occur in the remainder. -/

noncomputable section

namespace EulerPacketGraphHessian

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerGraphPullback
  EulerLiftedGradientSpace
open scoped ContDiff

def fastForce (a : LiftTangent → ℝ) (k : ℝ) (m : Space) (Y : Space → Space)
    (J : Space → Space →L[ℝ] Space) (x : Space) : Space :=
  k⁻¹ • (a (graphMap k m (Y x)) • transportedNormal m J x)

def fastHessianRemainder (a : LiftTangent → ℝ) (k : ℝ) (m : Space) (Y : Space → Space)
    (J : Space → Space →L[ℝ] Space) (x : Space) : Space →L[ℝ] Space :=
  k⁻¹ • (a (graphMap k m (Y x)) • fderiv ℝ (transportedNormal m J) x +
    (((fderiv ℝ a (graphMap k m (Y x))).comp (inl ℝ Space ℝ)).comp (J x)).smulRight
      (transportedNormal m J x))

theorem fastForce_hasFDerivAt (a : LiftTangent → ℝ) (k : ℝ) (hk : k ≠ 0)
    (m : Space) (Y : Space → Space) (J : Space → Space →L[ℝ] Space)
    (x : Space) (hY : HasFDerivAt Y (J x) x) (hJ : DifferentiableAt ℝ J x)
    (ha : DifferentiableAt ℝ a (graphMap k m (Y x))) :
    HasFDerivAt (fastForce a k m Y J)
      (angularDerivative a (graphMap k m (Y x)) •
        rankOne ℝ (transportedNormal m J x) (transportedNormal m J x)+
          fastHessianRemainder a k m Y J x) x := by
  have hgraph : HasFDerivAt (fun y => graphMap k m (Y y)) ((graphMap k m).comp (J x)) x :=
    (graphMap k m).hasFDerivAt.comp x hY
  have hcomp := ha.hasFDerivAt.comp x hgraph
  have hn : DifferentiableAt ℝ (transportedNormal m J) x :=
    (adjoint.differentiableAt.comp x hJ).clm_apply (differentiableAt_const m)
  convert! (hcomp.smul hn.hasFDerivAt).const_smul k⁻¹ using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [fastHessianRemainder,angularDerivative,add_apply,smul_apply,comp_apply,
    smulRight_apply,rankOne_apply,graph_decomposition,map_add,map_smul,smul_eq_mul,inl_apply,
    Function.comp_apply]
  rw [← (J x).adjoint_inner_left v m]
  dsimp only [transportedNormal]
  match_scalars <;> field_simp
  all_goals ring

theorem fastHessianRemainder_norm_le (a : LiftTangent → ℝ) (k : ℝ) (m : Space)
    (Y : Space → Space) (J : Space → Space →L[ℝ] Space) (x : Space) :
    ‖fastHessianRemainder a k m Y J x‖ ≤
      |k⁻¹| * (|a (graphMap k m (Y x))| * ‖fderiv ℝ (transportedNormal m J) x‖ +
        ‖fderiv ℝ a (graphMap k m (Y x))‖ * ‖J x‖ * ‖transportedNormal m J x‖) := by
  unfold fastHessianRemainder
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,norm_smulRight_apply]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_inl, mul_one] using
    opNorm_comp_le (fderiv ℝ a (graphMap k m (Y x))) (inl ℝ Space ℝ)

theorem norm_fderiv_smul_unit (a : LiftTangent → ℝ) (m : Space) (hm : ‖m‖=1)
    (z : LiftTangent) (ha : DifferentiableAt ℝ a z) :
    ‖fderiv ℝ (fun y => a y • m) z‖ = ‖fderiv ℝ a z‖ := by
  rw [(ha.hasFDerivAt.smul_const m).fderiv,norm_smulRight_apply,hm,mul_one]

end EulerPacketGraphHessian
