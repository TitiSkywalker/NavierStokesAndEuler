module

public import Euler.MeanHarmonicLaplacian
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.List.Notation
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Harmonicity of actual coordinate derivatives on an open subset of R³. -/

noncomputable section

namespace EulerMeanHarmonic

open InnerProductSpace Laplacian EulerSmoothLimit EulerVectorCalculus
open scoped ContDiff Topology

theorem partialDerivative_sum (f : Fin 3 → Space → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) j x :
    partialDerivative (∑ i : Fin 3, f i ·) j x =
      ∑ i, partialDerivative (f i) j x := by
  unfold partialDerivative
  rw [(HasFDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    (((hf i).differentiable (by simp)).differentiableAt).hasFDerivAt)).fderiv]
  simp

theorem laplacian_partialDerivative f (hf : ContDiff ℝ ∞ f)
    i x :
    Δ (partialDerivative f i) x = partialDerivative (Δ f) i x := by
  rw [laplacian_eq_coordinate_sum _ (contDiff_partialDerivative f hf i) x, (funext fun y => laplacian_eq_coordinate_sum f hf y : Δ f = fun y => ∑ j, partialDerivative (partialDerivative f j) j y),
    partialDerivative_sum _ (fun j => contDiff_partialDerivative _
      (contDiff_partialDerivative f hf j) j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(funext fun y => partialDerivative_comm f (hf.of_le (by simp)) i j y : partialDerivative (partialDerivative f i) j =
      partialDerivative (partialDerivative f j) i)]
  exact partialDerivative_comm (partialDerivative f j)
    ((contDiff_partialDerivative f hf j).of_le (by simp)) i j x

/-- Differentiating a harmonic function preserves harmonicity on the same open set. -/
theorem partialDerivative_harmonic_on (f : Space → ℝ) (hf : ContDiff ℝ ∞ f)
    U (hU : IsOpen U) (hh : ∀ x ∈ U, Δ f x = 0) i :
    ∀ x ∈ U, Δ (partialDerivative f i) x = 0 := by
  intro x hx
  rw [laplacian_partialDerivative f hf i x]
  unfold partialDerivative
  rw [(show Δ f =ᶠ[nhds x] (fun _ => (0 : ℝ)) by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hh y hy).fderiv_eq]
  simp

def wordDerivative : List (Fin 3) → (Space → ℝ) → Space → ℝ
  | [], f => f
  | i :: word, f => partialDerivative (wordDerivative word f) i

theorem wordDerivative_smooth word f
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wordDerivative word f) := by
  induction word with
  | nil => exact hf
  | cons i word ih => exact contDiff_partialDerivative _ ih i

end EulerMeanHarmonic
