module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Decay of all derivatives of a smooth periodic force with bounded time support

Each actual iterated derivative is continuous and spatially periodic, hence
bounded on a compact time interval after reduction to a fundamental cube.
Beyond the time support it is zero by locality of differentiation.
-/

namespace NavierStokes.CompactForceDecay

noncomputable section

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

/-- Integer coordinate translation. -/
def integerShift (n : Fin 3 → ℤ) : Space :=
  ∑ i, n i • coordinateVector i

@[simp] theorem integerShift_apply n j :
    integerShift n j = (n j : ℝ) := by
  change (EuclideanSpace.proj j) (integerShift n) = _
  simp [integerShift, coordinateVector, zsmul_eq_mul]

variable {V : Type*}

theorem periodic_integerShift {g : SpaceTime → V}
    (hg : UnitSpatialPeriodsOn univ g) t n :
    Function.Periodic (fun x => g (t, x)) (integerShift n) := by
  have hA (i : Fin 3) : Function.Periodic (fun x => g (t, x))
      (coordinateVector i) := fun x => hg t (mem_univ _) x i
  exact (fun s ↦ show Function.Periodic (fun x => g (t, x))
      (∑ i ∈ s, n i • coordinateVector i) by
      induction s using Finset.induction_on with
      | empty => intro x; simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((hA i).zsmul (n i)).add_period ih) Finset.univ

section Normed

variable [NormedAddCommGroup V]

variable [NormedSpace ℝ V]

/-- Unit spatial periods pass to the full derivative tensor, including all
time and mixed derivatives. No derivative bound is assumed here. -/
theorem iteratedFDeriv_periods {f : SpaceTime → V}
    (hf : UnitSpatialPeriodsOn univ f) m :
    UnitSpatialPeriodsOn univ (iteratedFDeriv ℝ m f) := by
  intro t _ x i
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f)
    m (0, coordinateVector i) (t, x)
  rw [(show (fun z => f (z + (0, coordinateVector i))) = f by
      funext z
      change f (z.1 + 0, z.2 + coordinateVector i) = f z
      simpa [add_zero] using hf z.1 (mem_univ _) z.2 i)] at hd
  simpa using hd.symm

/-- Differentiation is local: every full derivative vanishes at times strictly
after a uniform zero-tail threshold, including derivative order zero. -/
theorem iteratedFDeriv_eq_zero_after {f : SpaceTime → V} {T}
    (hzero : ∀ t, T ≤ t → ∀ x, f (t, x) = 0)
    m {t} (ht : T < t) x :
    iteratedFDeriv ℝ m f (t, x) = 0 := by
  have heq : f =ᶠ[𝓝 (t, x)] (fun _ => 0) := by
    have hU : {z | T < z.1} ∈ 𝓝 (t, x) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds ht
    filter_upwards [hU] with z hz
    exact hzero z.1 hz.le z.2
  have hj := (by simpa [nhdsWithin_univ] using heq : f =ᶠ[𝓝[univ] (t, x)] (fun _ => 0)).iteratedFDerivWithin_eq heq.self_of_nhds m (𝕜 := ℝ)
  simpa [iteratedFDerivWithin_univ] using hj

end Normed

/-- The four coordinate directions in the product spacetime norm. -/
def spacetimeCoordinate : Fin 4 → SpaceTime :=
  Fin.cases (1, 0) (fun i => (0, coordinateVector i))

@[simp] theorem norm_spacetimeCoordinate i : ‖spacetimeCoordinate i‖ = 1 := by
  refine Fin.cases ?_ ?_ i
  · simp [spacetimeCoordinate, Prod.norm_def]
  · intro j
    simp [spacetimeCoordinate, coordinateVector]

/-- Evaluating a full derivative on coordinate unit vectors, then taking one
output component, is controlled by its full multilinear operator norm. -/
theorem mixed_component_le_full (f : VelocityField) m z
    (directions : Fin m → Fin 4) j :
    |(iteratedFDeriv ℝ m f z (fun i => spacetimeCoordinate (directions i))) j| ≤
      ‖iteratedFDeriv ℝ m f z‖ := by
  have hB := PiLp.norm_apply_le
    (iteratedFDeriv ℝ m f z (fun i => spacetimeCoordinate (directions i))) j
  have hop := (iteratedFDeriv ℝ m f z).le_opNorm
    (fun i => spacetimeCoordinate (directions i))
  have hA : ‖iteratedFDeriv ℝ m f z (fun i => spacetimeCoordinate (directions i))‖ ≤
      ‖iteratedFDeriv ℝ m f z‖ := by simpa using hop
  simpa [Real.norm_eq_abs] using hB.trans hA

end

end NavierStokes.CompactForceDecay
