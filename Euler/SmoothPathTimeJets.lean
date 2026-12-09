module

public import Euler.FinitePathTensorIntegral
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
open ContinuousLinearMap

@[expose] public section

/-! An actual smooth family of time paths carries the differentiated time
equation at every spatial order. This is proved by the bounded Bochner
integral identity, rather than assumed commutation of derivatives. -/

noncomputable section


open scoped ContDiff

namespace EulerSmoothPathTimeJets
open scoped ContDiff

open Set EulerContinuousTimeIntegral EulerVolterraConvolution EulerFinitePathTensor

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T,V))
  (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)

def jetFamily (n : ℕ) (x : E) : C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V) :=
  tensorPathMap n (iteratedFDeriv ℝ n f x)

include hf in
theorem jetFamily_contDiff n : ContDiff ℝ ∞ (jetFamily T f n) := by
  exact (contDiff (𝕜 := ℝ) (n := ∞)
    (E := E [×n]→L[ℝ] C(Icc (0 : ℝ) T,V))
    (F := C(Icc (0 : ℝ) T,E [×n]→L[ℝ] V)) (tensorPathMap n)).comp
    (hf.iteratedFDeriv_right (by simp))

include hf in
theorem jetFamily_apply n x t :
    jetFamily T f n x t = iteratedFDeriv ℝ n (f · t) x :=
  tensorPath_iteratedFDeriv f hf n x t

variable (hd : ∀ x (t : Icc (0 : ℝ) T),
  HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

include hf hq hd in
theorem jetFamily_integral n x :
    jetFamily T f n x =
      (const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) + integral T hT (jetFamily T q n x) := by
  let K : C(Icc (0 : ℝ) T,V) →L[ℝ] C(Icc (0 : ℝ) T,V) :=
    (const ℝ (Icc (0 : ℝ) T)).comp
      (ContinuousMap.evalCLM ℝ ⟨0,le_rfl,hT⟩)
  let J : C(Icc (0 : ℝ) T,V) →L[ℝ] C(Icc (0 : ℝ) T,V) := integral T hT
  have hp := congrArg (tensorPathMap n) ((congrArg (fun g => iteratedFDeriv ℝ n g x) (show f = (K ∘ f) + (J ∘ q) by
      funext y
      apply ContinuousMap.ext
      intro t
      change f y t = f y ⟨0,le_rfl,hT⟩ + integral T hT (q y) t
      simpa [extendPath, projIcc_of_mem hT t.property,
        projIcc_of_mem hT ⟨le_rfl,hT⟩] using (eq_initial_add_integral T hT (q y) (extendPath T hT (f y)) (hd y) t))).trans ((iteratedFDeriv_add_apply (i := n) (x := x)
      ((K.contDiff.comp hf : ContDiff ℝ ∞ (K ∘ f)).contDiffAt.of_le (by simp)) ((J.contDiff.comp hq : ContDiff ℝ ∞ (J ∘ q)).contDiffAt.of_le (by simp))).trans (congrArg₂ (fun A B => A+B) (K.iteratedFDeriv_comp_left (x := x) hf.contDiffAt (by simp : (n : ℕ∞) ≤ ∞)) (J.iteratedFDeriv_comp_left (x := x) hq.contDiffAt (by simp : (n : ℕ∞) ≤ ∞)))))
  simp only [map_add] at hp
  exact hp.trans (congrArg₂ (fun a b => a+b)
    (tensorPath_const (E := E) (V := V) (K := Icc (0 : ℝ) T) n
        ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) : tensorPathMap n (K.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)) =
      (const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x))) (tensorPath_integral T hT n _))

include hf hq hd in
theorem jetFamily_hasDerivWithinAt n x t :
    HasDerivWithinAt (extendPath T hT (jetFamily T f n x))
      (jetFamily T q n x t) (Icc (0 : ℝ) T) t := by
  rw [(congrArg (fun p => extendPath T hT p) (jetFamily_integral T hT f q hf hq hd n x))]
  exact (integral_hasDerivWithinAt T hT (jetFamily T q n x) t).const_add _

end EulerSmoothPathTimeJets
