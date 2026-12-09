module

public import Euler.TransverseGramInverse
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Compatible spatial maps commute with the genuine positive Gram inverse. -/

noncomputable section

namespace EulerGramNaturality

open ContinuousLinearMap InnerProductSpace EulerTransverseGramInverse

variable {U V E F : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem adjoint_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q : U →L[ℝ] E) (R : V →L[ℝ] F)
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) f :
    R.adjoint (B f) = A (Q.adjoint f) := by
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left,← adjoint_inner_right,← hback,
      ← adjoint_inner_left,adjoint_inner_right]

/-- In particular the actual acceleration formula respects a compatible
coordinate map and physical map. -/
theorem acceleration_intertwines (A : U →L[ℝ] V) (B : E →L[ℝ] F)
    (Q Q₁ : U →L[ℝ] E) (R R₁ : V →L[ℝ] F)
    c hc hQ
    d hd hR
    (hforward : ∀ u, R (A u) = B (Q u))
    (hforward₁ : ∀ u, R₁ (A u) = B (Q₁ u))
    (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) f v :
    gramInverse R d hd hR (R.adjoint (B f-(2 : ℝ) • R₁ (A v))) =
      A (gramInverse Q c hc hQ (Q.adjoint (f-(2 : ℝ) • Q₁ v))) := by
  rw [hforward₁,← map_smul,← map_sub,adjoint_intertwines A B Q R hback,
    (fun A B
      Q R
      c (hc : 0 < c) (hQ : ∀ u, c*‖u‖^2 ≤ ‖Q u‖^2)
      d hd hR
      (hforward : ∀ u, R (A u) = B (Q u))
      (hback : ∀ v, Q (A.adjoint v) = B.adjoint (R v)) f ↦ show gramInverse R d hd hR (A f) = A (gramInverse Q c hc hQ f) by
        have he := (fun u ↦ show gram R (A u) = A (gram Q u) by
            change R.adjoint (R (A u)) = _
            rw [hforward,adjoint_intertwines A B Q R hback]
            rfl) (gramInverse Q c hc hQ f)
        rw [gram_inverse_apply] at he
        have hi := congrArg (gramInverse R d hd hR) he
        rw [inverse_gram_apply] at hi
        exact hi.symm) A B Q R c hc hQ d hd hR hforward hback]

end EulerGramNaturality
