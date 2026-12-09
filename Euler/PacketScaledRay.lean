module

public import Euler.PacketMovingRay
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
open Finset

@[expose] public section

/-! The actual ray in the source time and coordinate scaling. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

def physicalTime (t₀ a ε τ : ℝ) : ℝ := t₀ + (ε/a)*τ

theorem physicalTime_hasDerivAt t₀ a ε τ :
    HasDerivAt (physicalTime t₀ a ε) (ε/a) τ := by
  convert! ((hasDerivAt_id τ).const_mul (ε/a)).const_add t₀ using 1
  simp

theorem rayScale_ne_zero {ε} (hε : ε ≠ 0) i : rayScale ε i ≠ 0 := by
  unfold rayScale
  split_ifs
  · exact hε
  · exact one_ne_zero

def scaledRay (m v r : ℝ → Space) (s₀ t₀ a ε τ : ℝ) (i : Fin 3) : ℝ :=
  movingRay m v r (physicalTime t₀ a ε τ) i / (s₀*rayScale ε i)

/-- The same rescaling for actual one-sided time derivatives. -/
theorem scaledRay_hasDerivWithinAt B M
    {m v r} {s₀ t₀ a ε τ} {S U}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2*⟪m (physicalTime t₀ a ε τ),B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖^2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hr : HasDerivWithinAt r (-M.adjoint (r (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) i :
    HasDerivWithinAt (scaledRay m v r s₀ t₀ a ε · i)
      (∑ j, scaledRayEntry a ε
        (frameMatrix M (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))))
        (frameSkew (frameMatrix B (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))))
        i j * scaledRay m v r s₀ t₀ a ε τ j) U τ := by
  have h := ((movingRay_hasDerivWithinAt B M hm hv hr hm0 hv0 hmv i).comp τ
    (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap).div_const (s₀*rayScale ε i)
  rw [(fun {a ε s₀ : ℝ} ha (hε : ε ≠ 0) hs₀
      (M S : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) i ↦ show ((-(∑ j, (M j i-S j i)*R j))*(ε/a))/(s₀*rayScale ε i) =
        ∑ j, scaledRayEntry a ε M S i j*(R j/(s₀*rayScale ε j)) by
      rw [← sum_neg_distrib, sum_mul, sum_div]
      apply sum_congr rfl
      intro j _
      unfold scaledRayEntry
      field_simp [ha, hs₀, rayScale_ne_zero hε i, rayScale_ne_zero hε j]) ha hε hs₀] at h
  simpa [scaledRay, Function.comp_def] using h

end EulerPacketMovingFrame
