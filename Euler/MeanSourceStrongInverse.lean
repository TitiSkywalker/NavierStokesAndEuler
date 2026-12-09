module

public import Euler.MeanBoundaryPhysicalSupport
public import Euler.MeanStrongInverse
public import Euler.MeanSourceVariationalInverse
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! The actual strong mean inverse under the manuscript's spatial hypotheses. -/

noncomputable section

namespace EulerMeanSourceInverse

open MeasureTheory Set InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  EulerMeanHarmonic EulerMeanBoundary EulerLiftedPressure EulerTimeLp
  EulerMeanVariationalInverse EulerVolterraConvolution
open scoped NNReal

/-- The constructed source mean inverse has H² solenoidal coordinates and the
original compact-support-producing initial velocity condition. -/
theorem sourceMeanSolver_strong (T : ℝ) (hT : 0 ≤ T) ℓ hℓ
    (M : Space → Space →L[ℝ] Space) (hM : AEStronglyMeasurable M volume)
    (C : ℝ≥0) (hC : ∀ x, ‖M x‖ ≤ C)
    Be Bc L r hBe hBc
    hL hr hrquarter
    (hext : ∀ x, r ≤ ‖ℓ • x‖ → ∀ v, -Be * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (hcore : ∀ x, ‖ℓ • x‖ < r → ∀ v, -Bc * ‖v‖^2 ≤ ⟪M x v, v⟫_ℝ)
    (FInv F F₁ F₂ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) K hK
    hF0
    hH
    hsmall
    (hF : ∀ t,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x)
    (hF₁₀ : F₁ ⟨0, le_rfl, hT⟩ = coefficientOperator M hM C hC)
    (hODE : ∀ t, F₂ t = -(H t).comp (F t)) f :
    Nonempty (StrongMeanEvolution T hT FInv F F₁ (boundaryOperator (scaledCutoff ℓ hℓ)) L
      (sourceMeanSolver T hT ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter
        hext hcore FInv H K hK hF0 hH hsmall f) f) :=
  meanSolver_strong T hT FInv F F₁ F₂ H (coefficientOperator M hM C hC)
    (boundaryOperator (scaledCutoff ℓ hℓ)) L K (effectiveNegativeBound Be Bc r)
    hK (effectiveNegativeBound_nonneg Be Bc r hBe hBc hr) hF0 hH
    (scaled_mean_boundary_lower_bound ℓ hℓ M hM C hC Be Bc L r hBe hBc hL hr hrquarter hext hcore)
    (source_smallness T K Be Bc r hsmall)
    hF hF₁ hInv hRight hF₁₀ hODE
    (fun z _ => boundaryOperator_solenoidal (scaledCutoff ℓ hℓ) z) f

end EulerMeanSourceInverse
