module

public import Euler.OrdinaryFieldAlgebra
public import Euler.OrdinaryH3Norms
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.OrdinaryWordBounds

@[expose] public section

/-! Literal scalar multiplication of smooth ordinary L² fields and all
of their genuine spatial derivatives. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Finset
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def scaleField (c : ℝ) (A : SmoothL2Field V) : SmoothL2Field V :=
  mapField (c • ContinuousLinearMap.id ℝ V) A

@[simp] theorem scaleField_field c (A : SmoothL2Field V) x :
    (scaleField c A).field x=c • A.field x := rfl

theorem scaleField_toLp c (A : SmoothL2Field V) :
    (scaleField c A).toLp=c • A.toLp := by aesop

theorem scaleField_jetLp c (A : SmoothL2Field V) n :
    (scaleField c A).jetLp n=c • A.jetLp n := by
  apply Lp.ext
  filter_upwards [(scaleField c A).jetLp_ae n,A.jetLp_ae n,Lp.coeFn_smul c (A.jetLp n)]
    with x hs ha hc
  simp only [hs, hc, Pi.smul_apply, ha]
  change iteratedFDeriv ℝ n (c • A.field ·) x=c • iteratedFDeriv ℝ n A.field x
  exact iteratedFDeriv_const_smul_apply (A.smooth.contDiffAt.of_le (by simp))

theorem scaleField_fderiv c (A : SmoothL2Field V) x :
    fderiv ℝ (scaleField c A).field x=c • fderiv ℝ A.field x :=
  ((A.smooth.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv

theorem scaleField_continuous {K} [TopologicalSpace K]
    c (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) n :
    Continuous (fun t => (scaleField c (A t)).jetLp n) :=
  continuous_jetLp_mapField _ A hA n

theorem tensorNorm_scaleField_le c (hc : 0 ≤ c) (hc1 : c ≤ 1)
    A q : tensorNorm q (scaleField c A) ≤ tensorNorm q A := by
  rw [(fun c A q ↦ show tensorNorm q (scaleField c A)=|c| * tensorNorm q A by simp [tensorNorm,scaleField_jetLp,norm_smul,Real.norm_eq_abs,mul_sum]),abs_of_nonneg hc]
  exact mul_le_of_le_one_left (tensorNorm_nonneg q A) hc1

end EulerOrdinarySobolev
