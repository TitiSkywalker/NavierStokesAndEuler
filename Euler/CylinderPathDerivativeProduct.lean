module

public import Euler.CylinderPathProductBounds
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! A literal product with one mixed cylinder derivative consumes exactly one shift. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderSobolev
  EulerParameterWordGevrey EulerGevrey EulerMetricTransport EulerLiftedWeakDerivative
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a => pathTranslate P a q))
  (i : Fin 4)

/-- The continuous L² path for one factor times an actual spatial or angular derivative. -/
def scalarDerivativeProductPath : C(K,LiftL2 P) :=
  scalarProductPath P L hL p (derivativePath P q i) hp (derivativePath_orbit P q hq i)

theorem scalarDerivativeProductPath_orbit :
    ContDiff ℝ ∞ (fun a =>
      pathTranslate P a (scalarDerivativeProductPath P L hL p q hp hq i)) :=
  scalarProductPath_orbit P L hL p (derivativePath P q i) hp (derivativePath_orbit P q hq i)

theorem pointField_scalarDerivativeProductPath t x :
    pointField P (scalarDerivativeProductPath P L hL p q hp hq i)
      (scalarDerivativeProductPath_orbit P L hL p q hp hq i) t x =
      L (pointField P p hp t x) •
        fieldFDeriv P (pointField P q hq t) x (standardDirection i) := by
  have h := pointField_scalarProductPath P L hL p (derivativePath P q i)
    hp (derivativePath_orbit P q hq i) t x
  rw [pointField_derivativePath P q hq] at h
  exact h

/-- Fixed-H6 external word bounds preserve the same radius, with one derivative shift. -/
theorem scalarDerivativeProductPath_majorant R A C
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C) d e a
    (hb : ∀ n, block standardDirection 6 (fun b => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b => pathTranslate P b q) n a ≤
      C*majorant R e n) n :
    block standardDirection 6 (fun b =>
      pathTranslate P b (scalarDerivativeProductPath P L hL p q hp hq i)) n a ≤
      (3*productBlockConstant P*A*C)*majorant R (d+e+1) n := by
  simpa [scalarDerivativeProductPath, Nat.add_assoc] using
    scalarProductPath_majorant P L hL p (derivativePath P q i)
      hp (derivativePath_orbit P q hq i) R A C hR hA hC d (e+1) a hb (fun j ↦ show block standardDirection 6
      (fun b => pathTranslate P b (derivativePath P q i)) j a ≤
        C*majorant R (e+1) j by
          simpa [majorant, show j+1+e=j+(e+1) by omega] using ((derivativePath_block_bound P q hq i 6 j a).trans (hc (j+1)))) n

end EulerCylinderPathProduct
