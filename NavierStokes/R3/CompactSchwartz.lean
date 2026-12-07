module

public import NavierStokes.R3.ProblemStatement
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

/-!
# Compact smooth test functions as Schwartz functions

Compact support is preserved by iterated derivatives. Consequently each
polynomially weighted derivative norm is continuous with compact support and
is bounded, giving a Schwartz map with the original function as its coercion.
-/


noncomputable section

open Set
open scoped ContDiff

namespace NavierStokesR3.CompactSchwartz
open scoped ContDiff

open ProblemStatement

/-- Polynomially weighted derivative norms of compact smooth functions are
bounded on all of space. -/
theorem weighted_derivative_bound (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  have hcompact :
      HasCompactSupport (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
    (hc.iteratedFDeriv n).norm.mul_left
  have hcontinuous :
      Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
    (continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuous hcontinuous
  exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

/-- A compactly supported smooth function defines a Schwartz function. -/
def ofCompactSupport (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : SchwartzMap Space ℂ where
  toFun := f
  smooth' := hf
  decay' := weighted_derivative_bound f hf hc

@[simp] theorem coe_ofCompactSupport (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (ofCompactSupport f hf hc : Space → ℂ) = f := rfl

@[simp] theorem ofCompactSupport_apply (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : Space) :
    ofCompactSupport f hf hc x = f x := rfl

/-- Passing to the Schwartz wrapper preserves topological support exactly. -/
@[simp] theorem tsupport_ofCompactSupport (f : Space → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    tsupport (ofCompactSupport f hf hc) = tsupport f := rfl

end NavierStokesR3.CompactSchwartz
