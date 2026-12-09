module

public import Euler.LpFiniteTensorReconstruction
public import Euler.ContinuousTimeIntegral
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
open ContinuousMultilinearMap

@[expose] public section

/-! A continuous multilinear map with continuous-path values gives a
genuine continuous path of tensors. Finite spatial coordinates establish
continuity; the actual operator norm is preserved without a coordinate
count in the bound. -/

noncomputable section


open scoped ContDiff

namespace EulerFinitePathTensor
open scoped ContDiff

variable {K E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def coordinates (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → V) :=
  ContinuousLinearMap.pi (fun w =>
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear
      (fun i => Module.finBasis ℝ E (w i)))

omit [FiniteDimensional ℝ V] in
theorem coordinates_injective n :
    Function.Injective (coordinates (E := E) (V := V) n) := by
  intro A B h
  apply toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ E)
  intro w
  exact congrFun h w

def reassembly (n : ℕ) :
    ((Fin n → Fin (Module.finrank ℝ E)) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (E := E) (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

theorem reassembly_coordinates n (A : E [×n]→L[ℝ] V) :
    reassembly n (coordinates n A) = A := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.2 (coordinates_injective n)) A

def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K,V)) : C(K, E [×n]→L[ℝ] V) where
  toFun t := reassembly n (fun w => A (fun i => Module.finBasis ℝ E (w i)) t)
  continuous_toFun := (reassembly (E := E) (V := V) n).continuous.comp
    (continuous_pi (fun w => (A (fun i => Module.finBasis ℝ E (w i))).continuous))

omit [CompactSpace K] in
theorem tensorPath_eq n (A : E [×n]→L[ℝ] C(K,V)) t :
    tensorPath n A t = (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A := by
  change reassembly n
    (coordinates n ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) = _
  exact reassembly_coordinates n _

omit [CompactSpace K] in
@[simp] theorem tensorPath_apply n (A : E [×n]→L[ℝ] C(K,V))
    t v : tensorPath n A t v = A v t := by
  rw [tensorPath_eq]
  rfl

theorem tensorPath_norm_le n (A : E [×n]→L[ℝ] C(K,V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact ((A v).norm_coe_le_norm t).trans (A.le_opNorm v)

def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →ₗ[ℝ] C(K, E [×n]→L[ℝ] V) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply ext
    intro v
    simp [tensorPath_apply, add_apply, ContinuousMap.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply ext
    intro v
    simp [tensorPath_apply, smul_apply,
      ContinuousMap.smul_apply, RingHom.id_apply]

def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →L[ℝ] C(K, E [×n]→L[ℝ] V) where
  toLinearMap := tensorPathLinear n
  cont := AddMonoidHomClass.continuous_of_bound (tensorPathLinear (K := K) (E := E) (V := V) n)
    1 (fun A => by
      change ‖tensorPath n A‖ ≤ 1 * ‖A‖
      simpa [one_mul] using tensorPath_norm_le n A)

@[simp] theorem tensorPathMap_apply n (A : E [×n]→L[ℝ] C(K,V))
    t v : tensorPathMap n A t v = A v t := tensorPath_apply n A t v

theorem tensorPath_iteratedFDeriv (f : E → C(K,V)) (hf : ContDiff ℝ ∞ f)
    n x t :
    tensorPathMap n (iteratedFDeriv ℝ n f x) t =
      iteratedFDeriv ℝ n (f · t) x := by
  change tensorPath n (iteratedFDeriv ℝ n f x) t = _
  rw [tensorPath_eq]
  exact ((ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left hf.contDiffAt
    (show (n : ℕ∞) ≤ ∞ by simp)).symm

end EulerFinitePathTensor
