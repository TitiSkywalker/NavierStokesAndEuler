module

public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.TacticsExtra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.FunLike.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Order.Basic
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.TypeTags
public import Mathlib.Order.WithBot
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.ToAdditive
public import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.UniformSpace.Defs
open Finset

@[expose] public section

/-!
# Bounds for actual Fréchet jets

Finite jet bounds on open domains, using `iteratedFDeriv` itself.  The product
estimates follow from Mathlib's higher-order Leibniz inequality.  No PDE,
construction, or prescribed derivative values are assumed here.
-/

namespace NavierStokes.JetBounds

noncomputable section

open scoped BigOperators ContDiff

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common bound for the actual derivatives of orders `0, ..., m` on `s`.
Smoothness is a separate hypothesis of the closure theorems. -/
def FiniteJetBound (m : ℕ) (f : D → E) (s : Set D) (C : ℝ) : Prop :=
  ∀ n, n ≤ m → ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C

/-- An order-dependent bound for all actual derivatives on `s`. -/
private def AllJetBound (f : D → E) (s : Set D) (C : ℕ → ℝ) : Prop :=
  ∀ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C n

theorem FiniteJetBound.mono {m} {f : D → E} {s} {A B}
    (hf : FiniteJetBound m f s A) (hAB : A ≤ B) : FiniteJetBound m f s B :=
  fun n hn x hx => (hf n hn x hx).trans hAB

theorem FiniteJetBound.nonneg {m} {f : D → E} {s} {C}
    (hf : FiniteJetBound m f s C) {x} (hx : x ∈ s) : 0 ≤ C :=
  (norm_nonneg _).trans (hf 0 (Nat.zero_le _) x hx)

theorem FiniteJetBound.norm_le {m} {f : D → E} {s} {C}
    (hf : FiniteJetBound m f s C) {x} (hx : x ∈ s) : ‖f x‖ ≤ C := by
  simpa [norm_iteratedFDeriv_zero] using hf 0 (Nat.zero_le _) x hx

/-- Taking a genuine Fréchet derivative consumes one derivative of the bound. -/
theorem FiniteJetBound.fderiv {m} {f : D → E} {s} {C}
    (hf : FiniteJetBound (m + 1) f s C) :
    FiniteJetBound m (fderiv ℝ f) s C := by
  intro n hn x hx
  rw [norm_iteratedFDeriv_fderiv]
  exact hf (n + 1) (Nat.add_le_add_right hn 1) x hx

/-- Addition in a finite `C^m` bound, on an arbitrary open domain. -/
theorem FiniteJetBound.add {m : ℕ} {f g : D → E} {s} {A B}
    (hs : IsOpen s) (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s)
    (hA : FiniteJetBound m f s A) (hB : FiniteJetBound m g s B) :
    FiniteJetBound m (fun x => f x + g x) s (A + B) := by
  intro n hn x hx
  rw [fun_iteratedFDeriv_add_apply ((hf.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hn) : ContDiffAt ℝ n f x) ((hg.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hn) : ContDiffAt ℝ n g x)]
  exact (norm_add_le _ _).trans (add_le_add (hA n hn x hx) (hB n hn x hx))

/-- Mathlib's Leibniz inequality stated with ambient derivatives on an open set. -/
theorem norm_iteratedFDeriv_bilinear_le_on (B : E →L[ℝ] F →L[ℝ] G)
    {f} {g} {s} {N}
    (hs : IsOpen s) (hf : ContDiffOn ℝ N f s) (hg : ContDiffOn ℝ N g s)
    {x : D} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hs.uniqueDiffOn hx hn
  have hf' (i : ℕ) := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i hs hx
  have hg' (i : ℕ) := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) i hs hx
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  simpa [hf', hg'] using h

/-- The scalar Leibniz inequality on an open set, with ambient derivatives. -/
theorem norm_iteratedFDeriv_mul_le_on {f g : D → ℝ} {s}
    {N} (hs : IsOpen s) (hf : ContDiffOn ℝ N f s)
    (hg : ContDiffOn ℝ N g s) {x} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx hn
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  simpa [(fun i ↦ iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i hs hx), (fun i ↦ iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) i hs hx)] using h

theorem sum_choose_real n :
    (∑ i ∈ range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- A bounded bilinear map obeys the explicit finite-order Leibniz bound. -/
theorem FiniteJetBound.bilinear {m : ℕ} (B : E →L[ℝ] F →L[ℝ] G)
    {f} {g} {s : Set D} {A C}
    (hs : IsOpen s) (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s)
    (hA : FiniteJetBound m f s A) (hC : FiniteJetBound m g s C) :
    FiniteJetBound m (fun x => B (f x) (g x)) s (‖B‖ * (2 : ℝ) ^ m * A * C) := by
  intro n hn x hx
  calc
    _ ≤ ‖B‖ * ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ :=
      norm_iteratedFDeriv_bilinear_le_on B hs hf hg hx (by exact_mod_cast hn)
    _ ≤ ‖B‖ * ((2 : ℝ) ^ m * A * C) :=
      mul_le_mul_of_nonneg_left ((fun {m n : ℕ} {f : D → E} {g : D → F}
      {s : Set D} {A B : ℝ} (hA : FiniteJetBound m f s A)
      (hB : FiniteJetBound m g s B) (hn : n ≤ m) {x : D} (hx : x ∈ s) ↦ show (∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖) ≤
        (2 : ℝ) ^ m * A * B by
          have hA0 : 0 ≤ A := hA.nonneg hx
          calc
            _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A * B := by
              apply sum_le_sum
              intro i hi
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left (hA i ((Nat.le_of_lt_succ (mem_range.1 hi) : i ≤ n).trans hn) x hx) (Nat.cast_nonneg _)
              · exact hB (n - i) ((Nat.sub_le _ _).trans hn) x hx
              · exact norm_nonneg _
              · exact mul_nonneg (Nat.cast_nonneg _) hA0
            _ = (2 : ℝ) ^ n * A * B := by
              rw [← sum_mul, ← sum_mul, sum_choose_real]
            _ ≤ (2 : ℝ) ^ m * A * B := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hA0) (hB.nonneg hx : 0 ≤ B)) hA hC hn hx) (norm_nonneg B)
    _ = _ := by ring

/-- The order profile produced by the binomial Leibniz sum. -/
private def leibnizProfile (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A i * B (n - i)

private theorem binomial_norm_sum_le_profile {f : D → E} {g : D → F}
    {s} {A B} (hA : AllJetBound f s A)
    (hB : AllJetBound g s B) n {x} (hx : x ∈ s) :
    (∑ i ∈ range (n + 1), (n.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖) ≤
      leibnizProfile A B n := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (hA i x hx) (Nat.cast_nonneg _)
  · exact hB (n - i) x hx
  · exact norm_nonneg _
  · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hA i x hx))

end

end NavierStokes.JetBounds
