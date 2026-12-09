module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.LemmasAux
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.LocallyFinite

@[expose] public section

/-!
# Spatial periodization in physical Euclidean three-space

The periodization is the actual sum over integer lattice translations. A fixed
spatial support bound makes this family locally finite, uniformly in time.
Consequently every smoothness order is preserved. The construction agrees with
the original field on an explicit cube whenever the other translates vanish.
-/

noncomputable section

namespace NavierStokes.PeriodicLocalization

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

abbrev Lattice := Fin 3 → ℤ

/-- The integer lattice embedded in the Euclidean space of the PDE statement. -/
def lattice (n : Lattice) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (n i : ℝ))

@[simp] theorem lattice_apply n i :
    lattice n i = (n i : ℝ) := rfl

@[simp] theorem lattice_zero : lattice 0 = 0 := by
  ext i
  simp

@[simp] theorem lattice_add m n :
    lattice (m + n) = lattice m + lattice n := by
  ext i
  simp

@[simp] theorem lattice_single i :
    lattice (Pi.single i 1) = coordinateVector i := by
  ext j
  simp [coordinateVector, Pi.single_apply]

variable {V : Type*} [NormedAddCommGroup V]

/-- A spatial support bound, uniform over all physical times. -/
def SupportedInCube (r : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ z, f z ≠ 0 → ∀ i, |z.2 i| ≤ r

/-- Translate only in space; physical time is unchanged. -/
def translate (f : SpaceTime → V) (n : Lattice) (z : SpaceTime) : V :=
  f (z.1, z.2 - lattice n)

/-- The actual lattice sum, rather than an assumed periodic extension. -/
def periodize (f : SpaceTime → V) (z : SpaceTime) : V :=
  ∑' n, translate f n z

/-- A finite box in the three-dimensional integer lattice. -/
def latticeBox (N : ℕ) : Set Lattice :=
  {n | ∀ i, n i ∈ Icc (-(N : ℤ)) (N : ℤ)}

theorem finite_latticeBox N : (latticeBox N).Finite :=
  Finite.pi' (fun _ => finite_Icc _ _)

def latticeBoxFinset (N : ℕ) : Finset Lattice := (finite_latticeBox N).toFinset

@[simp] theorem mem_latticeBoxFinset N n :
    n ∈ latticeBoxFinset N ↔ n ∈ latticeBox N := by
  simp [latticeBoxFinset]

/-- Only a finite lattice box can contribute on a bounded spatial region. -/
theorem mem_latticeBox_of_translate_ne_zero {r R} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {N : ℕ} (hN : R + r ≤ (N : ℝ))
    {z} (hz : ‖z.2‖ ≤ R) {n}
    (hn : translate f n z ≠ 0) : n ∈ latticeBox N := by
  intro i
  have hni : |(n i : ℝ)| ≤ (N : ℝ) := by
    calc
      |(n i : ℝ)| = |z.2 i - (z.2 i - (n i : ℝ))| := by ring_nf
      _ ≤ |z.2 i| + |z.2 i - (n i : ℝ)| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (z.2 i) 0 (z.2 i - (n i : ℝ))
      _ ≤ R + r := add_le_add (show |z.2 i| ≤ R by
          exact (show |z.2 i| ≤ ‖z.2‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 i).trans hz) (show |z.2 i - (n i : ℝ)| ≤ r by simpa [translate] using hf (z.1, z.2 - lattice n) hn i)
      _ ≤ (N : ℝ) := hN
  exact ⟨by exact_mod_cast ((abs_le.1 hni).1), by exact_mod_cast ((abs_le.1 hni).2)⟩

/-- Locally, the infinite sum equals a single finite sum of smooth translates. -/
theorem periodize_locally_eq_sum {r} {f : SpaceTime → V}
    (hf : SupportedInCube r f) z :
    ∃ N, periodize f =ᶠ[𝓝 z]
      (∑ n ∈ latticeBoxFinset N, translate f n ·) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ᶠ w in 𝓝 z, ∀ n ∉ latticeBoxFinset N, translate f n w = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖z.2‖ + 1 + r)
    refine ⟨N, ?_⟩
    filter_upwards [((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds (by simp) : {w | ‖w.2‖ < ‖z.2‖ + 1} ∈ 𝓝 z)] with w hw n hn
    by_contra hne
    exact hn ((mem_latticeBoxFinset N n).2
      (mem_latticeBox_of_translate_ne_zero hf hN.le hw.le hne))
  refine ⟨N, hN.mono ?_⟩
  intro w hw
  exact tsum_eq_sum hw

section Regularity

variable [NormedSpace ℝ V]

/-- Spatial periodization preserves every given differentiability order,
in particular `m = ∞`, through locally finite sums. -/
theorem contDiff_periodize {r} {f : SpaceTime → V} {m}
    (hs : SupportedInCube r f) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (periodize f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N, hN⟩ := periodize_locally_eq_sum hs z
  exact (ContDiff.sum fun n _ => (fun {f : SpaceTime → V} {m : WithTop ℕ∞}
      (hf : ContDiff ℝ m f) n ↦ (hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)) : ContDiff ℝ m (translate f n))) hf n : ContDiff ℝ m
      (∑ n ∈ latticeBoxFinset N, translate f n ·)).contDiffAt.congr_of_eventuallyEq hN

/-- Periodization also preserves relative smoothness at time boundaries,
including the closed initial-time boundary in the PDE specification. -/
theorem contDiffOn_periodize {r} {f : SpaceTime → V} {m}
    {times} (hs : SupportedInCube r f)
    (hf : ContDiffOn ℝ m f (times ×ˢ (univ : Set Space))) :
    ContDiffOn ℝ m (periodize f) (times ×ˢ (univ : Set Space)) := by
  intro z hz
  obtain ⟨N, hN⟩ := periodize_locally_eq_sum hs z
  exact ((ContDiffOn.sum fun n _ => (fun {f : SpaceTime → V} {m : WithTop ℕ∞} {times : Set ℝ}
      (hf : ContDiffOn ℝ m f (times ×ˢ (univ : Set Space))) n ↦ show ContDiffOn ℝ m (translate f n) (times ×ˢ (univ : Set Space)) by
        apply hf.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        intro z hz
        exact ⟨hz.1, mem_univ _⟩) hf n : ContDiffOn ℝ m
      (∑ n ∈ latticeBoxFinset N, translate f n ·)
      (times ×ˢ (univ : Set Space))) z hz).congr_of_eventuallyEq
    (hN.filter_mono nhdsWithin_le_nhds) hN.self_of_nhds

end Regularity

/-- Reindexing the actual sum gives every integer lattice period. -/
theorem periodize_add_lattice (f : SpaceTime → V) t x m :
    periodize f (t, x + lattice m) = periodize f (t, x) := by
  unfold periodize translate
  calc
    (∑' n, f (t, x + lattice m - lattice n)) =
        ∑' n, f (t, x + lattice m - lattice (n + m)) :=
      ((Equiv.addRight m).tsum_eq _).symm
    _ = ∑' n, f (t, x - lattice n) := by
      apply tsum_congr
      intro n
      rw [lattice_add]
      congr 2
      abel

/-- The periods are the exact coordinate periods in the PDE specification. -/
theorem unitSpatialPeriodsOn_periodize (f : SpaceTime → V) times :
    UnitSpatialPeriodsOn times (periodize f) := by
  intro t _ x i
  simpa [lattice_single] using periodize_add_lattice f t x (Pi.single i 1)

/-- The open spatial cube on which other copies are excluded. -/
def innerCube (r : ℝ) : Set Space := {x | ∀ i, |x i| < 1 - r}

/-- Exact equality on an explicit open cube, uniformly over time. -/
theorem periodize_eq_on_innerCube {r} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {x} (hx : x ∈ innerCube r) t :
    periodize f (t, x) = f (t, x) := by
  simpa only [periodize, translate, lattice_zero, sub_zero] using (tsum_eq_single (L := SummationFilter.unconditional Lattice) (0 : Lattice)
      (fun n hn => (fun {r : ℝ} {f : SpaceTime → V}
        hf {x : Space} (hx : x ∈ innerCube r)
        t {n : Lattice} (hn : n ≠ 0) ↦ show translate f n (t, x) = 0 by
          by_contra hne
          apply hn
          funext i
          have hi : |x i - (n i : ℝ)| ≤ r := by
            simpa [translate] using hf (t, x - lattice n) hne i
          have hni : |(n i : ℝ)| < 1 := by
            calc
              |(n i : ℝ)| = |x i - (x i - (n i : ℝ))| := by ring_nf
              _ ≤ |x i| + |x i - (n i : ℝ)| := by
                simpa only [sub_zero, zero_sub, abs_neg] using
                  abs_sub_le (x i) 0 (x i - (n i : ℝ))
              _ < 1 := by have := hx i; linarith
          have hlo : (-1 : ℤ) < n i := by exact_mod_cast (abs_lt.1 hni).1
          have hhi : n i < (1 : ℤ) := by exact_mod_cast (abs_lt.1 hni).2
          change n i = 0
          omega) hf hx t hn))

theorem isOpen_innerCube r : IsOpen (innerCube r) := by
  change IsOpen {x : Space | ∀ i, |x i| < 1 - r}
  simp [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- Equality holds on a neighborhood of every point in the inner cube, so
local derivatives of the periodization also agree with those of the original. -/
theorem periodize_eventuallyEq {r} {f : SpaceTime → V}
    (hf : SupportedInCube r f) {z} (hz : z.2 ∈ innerCube r) :
    periodize f =ᶠ[𝓝 z] f := by
  filter_upwards [(((isOpen_innerCube r).preimage continuous_snd).mem_nhds hz : Prod.snd ⁻¹' innerCube r ∈ 𝓝 z)] with w hw
  exact periodize_eq_on_innerCube hf hw w.1

/-- For support strictly inside the fundamental cube, equality holds on the
whole closed fundamental cube, including its boundary. -/
theorem periodize_eq_on_unitCube {r} {f : SpaceTime → V}
    (hf : SupportedInCube r f) (hr : r < 1 / 2) {x : Space}
    (hx : ∀ i, |x i| ≤ 1 / 2) t :
    periodize f (t, x) = f (t, x) := by
  apply periodize_eq_on_innerCube hf (t := t)
  intro i
  have := hx i
  linarith

/-- Spatial periodization preserves every zero time slice. -/
theorem periodize_eq_zero_of_timeSlice {f : SpaceTime → V} {t}
    (hf : ∀ x, f (t, x) = 0) x : periodize f (t, x) = 0 := by grind [periodize, translate, tsum_zero]

/-- In particular, the common future time-support endpoint is preserved. -/
theorem compactFutureTimeSupport_periodize {f}
    (hf : CompactFutureTimeSupport f) : CompactFutureTimeSupport (periodize f) := by
  obtain ⟨T, hT, hA⟩ := hf
  exact ⟨T, hT, fun t ht x => periodize_eq_zero_of_timeSlice (hA t ht) x⟩

end NavierStokes.PeriodicLocalization
