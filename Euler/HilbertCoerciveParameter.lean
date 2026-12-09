module

public import Euler.TransverseVariationalOperator
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Parameter regularity of the genuinely constructed coercive inverse

The positive lower-bound certificate may vary with the parameter and need not
be differentiable. The inverse itself is the actual operator inverse, so its
regularity depends only on the operator coefficients.
-/

noncomputable section

open scoped ContDiff

namespace EulerHilbertCoerciveParameter
open scoped ContDiff

open ContinuousLinearMap InnerProductSpace EulerCoerciveProjection EulerInverseRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Changing the coercivity certificate does not affect parameter regularity
of the actual inverse operator. -/
theorem contDiff_coerciveInverse_variable
    {P} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : P → E →L[ℝ] E) (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    {n} (hreg : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x => coerciveInverse (A x) (c x) (hc x) (hA x)) := by
  rw [(show (fun x => coerciveInverse (A x) (c x) (hc x) (hA x)) =
      fun x => (A x).inverse by
      funext x
      exact coerciveInverse_eq_mapInverse (A x) (c x) (hc x) (hA x)), contDiff_iff_contDiffAt]
  intro x
  exact (show ContDiffAt ℝ n inverse (A x) by
      rw [← (show (coerciveEquiv (A x) (c x) (hc x) (hA x) : E →L[ℝ] E) = A x by
          ext v
          exact coerciveEquiv_apply (A x) (c x) (hc x) (hA x) v)]
      exact contDiffAt_map_inverse (coerciveEquiv (A x) (c x) (hc x) (hA x))).comp x hreg.contDiffAt

/-- Actual forcing-to-solution regularity for a parameterized coercive solve. -/
theorem contDiff_coerciveSolution_variable
    {P} [NormedAddCommGroup P] [NormedSpace ℝ P]
    A (c : P → ℝ) (hc : ∀ x, 0 < c x)
    (hA : ∀ x v, c x * ‖v‖^2 ≤ ⟪A x v, v⟫_ℝ)
    (f : P → E) {n} (hreg : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => coerciveInverse (A x) (c x) (hc x) (hA x) (f x)) :=
  (contDiff_coerciveInverse_variable A c hc hA hreg).clm_apply hf

end EulerHilbertCoerciveParameter
