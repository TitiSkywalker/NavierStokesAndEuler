module

public import Euler.IsometricActionCalculus
public import Euler.ParameterSobolevBlocks
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Fin

@[expose] public section

/-!
# Exact word-norm invariance along a genuine isometric orbit

Every actual derivative word of a smooth linear-isometric orbit is the orbit
of its derivative at zero. Consequently its fixed-Sobolev word block is
independent of the translation parameter, with constant one and no radius
change. This applies equally to spatial L² and its time-function spaces.
-/

noncomputable section

namespace EulerIsometricAction

open ContinuousLinearMap Finset EulerParameterWordGevrey
open scoped ContDiff

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (τ : X → E →ₗᵢ[ℝ] E) (hadd : ∀ a b u, τ a (τ b u) = τ (a+b) u)
  (hzero : ∀ u, τ 0 u = u)

def derivativeAtZero (u : E) (v : X) : E := fderiv ℝ (τ · u) 0 v

include hadd in
theorem derivativeAtZero_translation u (hu : ContDiff ℝ ∞ (τ · u)) v a :
    τ a (derivativeAtZero τ u v) = fderiv ℝ (τ · u) a v := (congrArg (fun D : X →L[ℝ] E => D v) (hasFDerivAt_all τ hadd u (fderiv ℝ (fun b => τ b u) 0)
      ((hu.differentiable (by simp) (0 : X)).hasFDerivAt) a).fderiv).symm

include hadd in
theorem derivativeAtZero_smooth u (hu : ContDiff ℝ ∞ (τ · u)) v :
    ContDiff ℝ ∞ (τ · (derivativeAtZero τ u v)) := by
  rw [(funext (derivativeAtZero_translation τ hadd u hu v ·) : (τ · (derivativeAtZero τ u v)) =
      fun a => fderiv ℝ (τ · u) a v)]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def wordAtZero (directions : ι → X) (u : E) {n : ℕ} (w : Fin n → ι) : E :=
  wordDerivative directions (τ · u) w 0

include hzero in
theorem wordAtZero_zero directions u (w : Fin 0 → ι) :
    wordAtZero τ directions u w = u :=
  Function.const (Type u_1) (hzero u) X

include hadd in
theorem wordAtZero_snoc (directions : ι → X) u (hu : ContDiff ℝ ∞ (τ · u))
    {n} (w : Fin n → ι) i :
    wordAtZero τ directions u (snoc w i) =
      wordAtZero τ directions (derivativeAtZero τ u (directions i)) w := by
  unfold wordAtZero
  rw [wordDerivative_snoc directions _ hu w i 0,(funext (fun a => (derivativeAtZero_translation τ hadd u hu (directions i) a).symm) : directional directions (τ · u) i =
      fun a => τ a (derivativeAtZero τ u (directions i)))]

include hadd hzero in
theorem wordAtZero_translation directions u (hu : ContDiff ℝ ∞ (τ · u))
    {n} (w : Fin n → ι) a :
    τ a (wordAtZero τ directions u w) = wordDerivative directions (τ · u) w a := by
  induction n generalizing u with
  | zero => simp [wordAtZero_zero τ hzero,wordDerivative_zero]
  | succ n ih =>
    rw [(show wordAtZero τ directions u w =
        wordAtZero τ directions (derivativeAtZero τ u (directions (w (last n)))) (init w) by simpa [snoc_init_self] using wordAtZero_snoc τ hadd directions u hu (init w) (w (last n))),ih _ (derivativeAtZero_smooth τ hadd u hu _) (init w)]
    simpa [snoc_init_self,(funext (fun b => (derivativeAtZero_translation τ hadd u hu _ b).symm) : directional directions (τ · u) (w (last n)) =
        fun b => τ b (derivativeAtZero τ u (directions (w (last n)))))] using
      (wordDerivative_snoc directions (τ · u) hu (init w) (w (last n)) a).symm

include hadd hzero in
theorem wordAtZero_smooth directions u (hu : ContDiff ℝ ∞ (τ · u))
    {n} (w : Fin n → ι) : ContDiff ℝ ∞ (τ · (wordAtZero τ directions u w)) := by simp_all [wordAtZero_translation, wordDerivative_contDiff]

variable [Fintype ι]

include hadd hzero in
theorem wordSum_orbit_constant (directions : ι → X) u (hu : ContDiff ℝ ∞ (τ · u))
    n a : wordSum directions (τ · u) n a =
      wordSum directions (τ · u) n 0 := by
  unfold wordSum
  apply sum_congr rfl
  intro w _
  rw [← wordAtZero_translation τ hadd hzero directions u hu w a]
  exact (τ a).norm_map (wordAtZero τ directions u w)

include hadd hzero in
theorem baseSize_orbit_constant (directions : ι → X) q u
    (hu : ContDiff ℝ ∞ (τ · u)) a :
    baseSize directions q (τ · u) a = baseSize directions q (τ · u) 0 := by
  unfold baseSize
  apply sum_congr rfl
  intro k _
  exact wordSum_orbit_constant τ hadd hzero directions u hu k a

include hadd hzero in
theorem block_orbit_constant (directions : ι → X) q u
    (hu : ContDiff ℝ ∞ (τ · u)) n a :
    block directions q (τ · u) n a = block directions q (τ · u) n 0 := by
  unfold block
  apply sum_congr rfl
  intro w _
  rw [((funext (wordAtZero_translation τ hadd hzero directions u hu w)).symm : wordDerivative directions (τ · u) w =
      fun b => τ b (wordAtZero τ directions u w))]
  exact baseSize_orbit_constant τ hadd hzero directions q _
    (wordAtZero_smooth τ hadd hzero directions u hu w) a

end EulerIsometricAction
