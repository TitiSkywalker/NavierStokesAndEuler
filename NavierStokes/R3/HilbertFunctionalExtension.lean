module

public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
open LinearMap

@[expose] public section

/-!
# Hilbert-space representation of a functional bounded through an embedding

A linear functional on a complex vector space that is bounded in the norm of an
injective linear map into a Hilbert space is represented by an inner product in
that Hilbert space. No topology on the source vector space is needed.
-/

namespace NavierStokesR3.HilbertFunctionalExtension

universe u v

variable {E : Type u} [AddCommGroup E] [Module ℂ E]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Transfer a functional to the range of an injective linear map, extend it by
Hahn–Banach, and represent the extension by the Hilbert-space inner product. -/
theorem exists_inner_representation (B : E →ₗ[ℂ] H)
    (hB : Function.Injective B) (F : E →ₗ[ℂ] ℂ) {C}
    (hbound : ∀ x, ‖F x‖ ≤ C * ‖B x‖) :
    ∃ q, ∀ x, F x = @inner ℂ H _ q (B x) := by
  let e : E ≃ₗ[ℂ] range B := LinearEquiv.ofInjective B hB
  let f : range B →ₗ[ℂ] ℂ := F.comp e.symm.toLinearMap
  let fc : range B →L[ℂ] ℂ := f.mkContinuous C (show ∀ z, ‖f z‖ ≤ C * ‖z‖ by
      intro z
      change ‖F (e.symm z)‖ ≤ C * ‖(z : H)‖
      simpa [(fun z ↦ show B (e.symm z) = (z : H) by
          change ((e (e.symm z) : range B) : H) = (z : H)
          rw [e.apply_symm_apply])] using hbound (e.symm z))
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq (range B) fc
  refine ⟨(InnerProductSpace.toDual ℂ H).symm G, ?_⟩
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  calc
    F x = fc (e x) := by simp [fc, f]
    _ = G ((e x : range B) : H) := (hG (e x)).symm
    _ = G (B x) := rfl

end NavierStokesR3.HilbertFunctionalExtension
