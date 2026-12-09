module

public import Euler.SmoothFieldSobolevTime
public import Euler.OrdinaryWordConstraints
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Meta
public import Init.Meta.Defs
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.CylinderSobolevOperators
public import Mathlib.Analysis.InnerProductSpace.Calculus
open EulerMeanSolenoidal

@[expose] public section

/-! Strong time differentiation of every actual ordinary L² word,
derived from the pointwise evolution and continuous L² spatial jets. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanOrdinaryLift
  EulerMeanSmoothRepresentative EulerCylinderSobolevSpace EulerLiftedGradientSpace
  EulerSmoothFieldSobolevTime EulerVolterraConvolution Finset
open scoped ContDiff

local instance instFactLtRealOfNat_euler_OrdinaryWordTime : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def ordinaryWordOperator {n : ℕ} (w : Fin n → Fin 3) :
    SobolevSpace 1 n →L[ℝ] L2 :=
  ordinaryLift.toContinuousLinearMap.adjoint.comp
    (wordOperator 1 ⟨⟨n, Nat.lt_succ_self n⟩,fun i => (w i).succ⟩)

theorem ordinaryWordOperator_apply A {n} w :
    ordinaryWordOperator w (ordinarySobolev n A.toLp A.translation_contDiff)=
      (wordField A w).toLp := by
  change ordinaryLift.toContinuousLinearMap.adjoint
    ((ordinarySobolev n A.toLp A.translation_contDiff).val
      ⟨⟨n,Nat.lt_succ_self n⟩,fun i => (w i).succ⟩)=_
  erw [ordinarySobolev_coordinate]
  have he (u : L2) : ordinaryLift.toContinuousLinearMap.adjoint (ordinaryLift u)=u :=
    congrArg (fun L => L u)
      ordinaryLift.adjoint_comp_self
  simp only [he, word_toLp_eq_orbit]
  change iteratedFDeriv ℝ n (EulerMeanSolenoidal.translation · A.toLp) 0
    (coordinateTuple (fun i => (w i).succ)) = _
  rw [(show coordinateTuple (fun i => (w i).succ)=(fun i => axis (w i)) by
      funext i
      simp [coordinateTuple,EulerCylinderSobolev.standardDirection_succ,axis])]
  rfl

variable {K : Type*} [TopologicalSpace K]

def ordinaryWordPath (A : K → SmoothL2Field Space)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) {n : ℕ} (w : Fin n → Fin 3) :
    C(K,L2) :=
  ⟨fun t => ordinaryWordOperator w (sobolevPath A hA n t),
    (ordinaryWordOperator w).continuous.comp (sobolevPath A hA n).continuous⟩

@[simp] theorem ordinaryWordPath_apply A
    hA {n} (w : Fin n → Fin 3) (t : K) :
    ordinaryWordPath A hA w t=(wordField (A t) w).toLp :=
  ordinaryWordOperator_apply (A t) w

theorem wordEnergy_continuous (A : K → SmoothL2Field Space)
    (hA : ∀ n, Continuous (fun t => (A t).jetLp n)) s :
    Continuous (fun t => wordEnergy s (A t)) := by
  apply continuous_finsetSum
  intro n _
  apply continuous_finsetSum
  intro w _
  exact ((ordinaryWordPath A hA w).continuous.congr (ordinaryWordPath_apply A hA w) : Continuous (fun t => (wordField (A t) w).toLp)).norm.pow 2

variable (T : ℝ) (hT : 0 ≤ T)
  (A B : Icc (0 : ℝ) T → SmoothL2Field Space)
  (hA : ∀ n, Continuous (fun t => (A t).jetLp n))
  (hB : ∀ n, Continuous (fun t => (B t).jetLp n))
  (hd : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r => (A (projIcc 0 T hT r)).field x)
      ((B ⟨t,ht.1.le,ht.2.le⟩).field x) t)

include hA hB hd in
theorem ordinaryWord_hasDerivWithinAt {n} (w : Fin n → Fin 3) t :
    HasDerivWithinAt (fun r => (wordField (A (projIcc 0 T hT r)) w).toLp)
      (wordField (B t) w).toLp (Icc (0 : ℝ) T) t := by
  simpa [Function.comp_def,extendPath,sobolevPath,ContinuousMap.coe_mk,
    ordinaryWordOperator_apply] using ((ordinaryWordOperator w).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
        (sobolevPath_hasDerivWithinAt T hT A B hA hB hd n t))

include hA hB hd in
theorem wordEnergy_hasDerivWithinAt s t :
    HasDerivWithinAt (fun r => wordEnergy s (A (projIcc 0 T hT r)))
      (2*(∑ n ∈ range (s+1), ∑ w : Fin n → Fin 3,
        ⟪(wordField (A t) w).toLp,(wordField (B t) w).toLp⟫_ℝ)) (Icc (0 : ℝ) T) t := by
  have hw (n : ℕ) (w : Fin n → Fin 3) :=
    (ordinaryWord_hasDerivWithinAt T hT A B hA hB hd w t).norm_sq
  simp [(projIcc_of_mem hT t.property : projIcc 0 T hT (t : ℝ)=t)] at hw
  simpa [wordEnergy,← mul_sum] using (HasDerivWithinAt.fun_sum (u := range (s+1))
      (fun n _ => HasDerivWithinAt.fun_sum (u := univ) (fun w _ => hw n w)))

end EulerOrdinarySobolev
