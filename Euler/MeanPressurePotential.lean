module

public import Euler.MeanCoefficientMultipliers
public import Euler.MeanWeakCurl
public import Euler.CanonicalGraphPotential
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Mathlib.LinearAlgebra.BilinearForm.Properties
open EuclideanSpace

@[expose] public section

/-! A canonically normalized actual scalar potential for ordinary mean pressure gradients. -/

noncomputable section

namespace EulerMeanPressure

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  EulerCanonicalGraphPotential EulerMeanCoefficients
open scoped ContDiff

/-- The concrete radial integral gives a fixed additive normalization, not just an existential pressure. -/
theorem gradientSpace_radial_potential p (hp : p ∈ gradientSpace)
    g (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (radialPotential g) ∧ radialPotential g 0 = 0 ∧
      ∀ x, gradient (radialPotential g) x = g x := by
  obtain ⟨q, hq, hA⟩ := (show ∃ q, ContDiff ℝ ∞ q ∧ ∀ x, gradient q x = g x by
      apply EulerGraphPullback.smooth_gradient_potential g hg
      intro x a b
      exact (fun L
          (hL : ∀ i j, (L (single i 1)) j = (L (single j 1)) i)
          (a b : Space) ↦ show ⟪L a, b⟫_ℝ = ⟪L b, a⟫_ℝ by
          let B : LinearMap.BilinForm ℝ Space := (innerₗ Space).comp L.toLinearMap
          exact ((LinearMap.BilinForm.isSymm_iff_basis (basisFun (Fin 3) ℝ).toBasis).2 (fun i j => by
              change ⟪L ((basisFun (Fin 3) ℝ).toBasis i),
                  (basisFun (Fin 3) ℝ).toBasis j⟫_ℝ =
                ⟪L ((basisFun (Fin 3) ℝ).toBasis j),
                  (basisFun (Fin 3) ℝ).toBasis i⟫_ℝ
              simpa [OrthonormalBasis.coe_toBasis, basisFun_apply,
                inner_single_right, RCLike.conj_to_real, one_mul] using hL i j) : LinearMap.BilinForm.IsSymm B).eq a b) (fderiv ℝ g x)
        (gradientSpace_classical_curl_zero p hp g hrep hg x) a b)
  exact ⟨radialPotential_smooth g hg.continuous q hq hA,
    radialPotential_zero g, radialPotential_gradient g hg.continuous q hq hA⟩

/-- An F-adjoint pressure residual is the actual pullback of a scalar gradient. -/
theorem weighted_pressure_has_potential (F FT : Field) (hFT : ∀ x, FT x = (F x).adjoint)
    r (hr : (multiplier F).adjoint r ∈ gradientSpace)
    g (hrep : r =ᵐ[volume] g)
    (hg : ContDiff ℝ ∞ (fun x => (F x).adjoint (g x))) :
    ContDiff ℝ ∞ (radialPotential (fun x => (F x).adjoint (g x))) ∧
      radialPotential (fun x => (F x).adjoint (g x)) 0 = 0 ∧
      ∀ x, gradient (radialPotential (fun x => (F x).adjoint (g x))) x =
        (F x).adjoint (g x) := by
  apply gradientSpace_radial_potential ((multiplier F).adjoint r) hr
    (fun x => (F x).adjoint (g x)) ?_ hg
  rw [← multiplier_adjoint F FT hFT]
  filter_upwards [multiplier_ae FT r, hrep] with x hx hrx
  simp only [hx, hrx, hFT]

end EulerMeanPressure
