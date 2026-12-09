module

public import NavierStokes.PeriodicLocalization
public import NavierStokes.R3.ProblemStatement
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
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
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

/-!
# Support of the periodic construction on its fundamental cube

The periodic lift is not compactly supported on all of R³. These lemmas
record the correct support statement after intersecting its topological
support with the closed fundamental cube. An extension after the singular
time is used only to make the periodizing lattice family uniformly locally finite.
-/

noncomputable section

namespace NavierStokes.PeriodicPaper

open ProblemStatement PeriodicLocalization Set Filter
open scoped Topology ContDiff

/-- The interior of the centered fundamental unit cube. -/
def fundamentalInterior : Set Space := {x | ∀ i, |x i| < 1 / 2}

/-- The closed centered fundamental unit cube. -/
def fundamentalCube : Set Space := {x | ∀ i, |x i| ≤ 1 / 2}

/-- An arbitrary zero extension after the singular time. -/
def beforeOne {V : Type*} [Zero V] (g : SpaceTime → V) (z : SpaceTime) : V :=
  if z.1 < 1 then g z else 0

theorem beforeOne_eq {V} [Zero V] (g : SpaceTime → V)
    {z} (hz : z.1 < 1) : beforeOne g z = g z := by
  simp [beforeOne, ite_eq_left hz]

theorem beforeOne_eventuallyEq {V} [Zero V] (g : SpaceTime → V)
    {z} (hz : z.1 < 1) : beforeOne g =ᶠ[𝓝 z] g := by
  filter_upwards [continuous_fst.continuousAt.eventually_lt_const hz] with w hw
  exact beforeOne_eq g hw

theorem beforeOne_smooth {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain) :
    ContDiffOn ℝ ∞ (beforeOne g) preSingularDomain := by
  apply hg.congr
  intro z hz
  exact beforeOne_eq g hz.1.2

theorem beforeOne_supported {V} [NormedAddCommGroup V]
    {g : SpaceTime → V} {r}
    (hg : ∀ t < (1 : ℝ), ∀ x, g (t, x) ≠ 0 → ∀ i, |x i| ≤ r) :
    SupportedInCube r (beforeOne g) := by
  intro z hz
  by_cases ht : z.1 < 1
  · exact hg z.1 ht z.2 (by simpa [beforeOne, ite_eq_left ht] using hz)
  · exact False.elim (hz (by simp [beforeOne, ite_eq_right ht]))

/-- Lattice periodization preserves unbounded speed when the original
support is contained strictly within the fundamental cube. -/
theorem speedUnbounded_periodize {u : VelocityField} {r}
    (hu : SupportedInCube r u) (hr : r < 1 / 2) (h : SpeedUnboundedAtOne u) :
    SpeedUnboundedAtOne (periodize u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hB, hA⟩ := h M hM δ hδ
  exact ⟨t, x, ht, hB, by rwa [periodize_eq_on_unitCube hu hr (fun i => (hu (t, x) (show u (t, x) ≠ 0 by
      intro hz
      rw [hz, norm_zero] at hA
      linarith) i).trans hr.le : ∀ i, |x i| ≤ 1 / 2)]⟩

theorem speedUnbounded_beforeOne {u} (h : SpeedUnboundedAtOne u) :
    SpeedUnboundedAtOne (beforeOne u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hA, hB⟩ := h M hM δ hδ
  exact ⟨t, x, ht, hA, by rwa [beforeOne_eq u ht.2]⟩

/-- Inside the closed fundamental cube the support of the periodized field
is contained in the original compact set, including at cube boundary points. -/
theorem periodize_tsupport_on_fundamentalCube {V} [NormedAddCommGroup V]
    {g : SpaceTime → V} {r} {K}
    (hg : SupportedInCube r g) (hr : r < 1 / 2) {t}
    (hK : tsupport (fun x => g (t, x)) ⊆ K) :
    tsupport (fun x => periodize g (t, x)) ∩ fundamentalCube ⊆ K := by
  rintro x ⟨hx, hA⟩
  by_contra hB
  exact (notMem_tsupport_iff_eventuallyEq.2 ((show (fun y => periodize g (t, y)) =ᶠ[𝓝 x]
      (fun y => g (t, y)) by
      filter_upwards [(isOpen_innerCube r).mem_nhds (show x ∈ innerCube r by
          intro i
          have := hA i
          linarith)] with y hy
      exact periodize_eq_on_innerCube hg hy t).trans (notMem_tsupport_iff_eventuallyEq.1 (fun h => hB (hK h) : x ∉ tsupport (fun y => g (t, y)))))) hx

/-- Compact spacetime support gives a common future time endpoint. -/
theorem compactFutureTimeSupport_of_hasCompactSupport {f : VelocityField}
    (hf : HasCompactSupport f) : CompactFutureTimeSupport f := by
  obtain ⟨B, hB⟩ := (hf.image continuous_fst).bddAbove
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  intro t ht x
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hBt : t ≤ B := hB ⟨(t, x), hz, rfl⟩
  have := le_max_left B 0
  linarith

end NavierStokes.PeriodicPaper
