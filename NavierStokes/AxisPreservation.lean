module

public import NavierStokes.SolenoidalDiagonal
public import NavierStokes.PhysicalWaveSum
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Preservation of the axis value under annular corrections

Actual physical wave sums vanish on a neighborhood of each preterminal
axis point. Local finiteness, first in labels and then in diagonal stages,
therefore preserves the zeroth potential's curl. No uniform radius in the
stage number and no estimate on the final velocity are assumed.
-/

namespace NavierStokes.AxisPreservation

noncomputable section

open Set Filter Function ProblemStatement PhysicalWaveSum SolenoidalDiagonal
open scoped Topology BigOperators

/-- Only finitely many zero germs are intersected at each positive-scale
point. There is no common support radius assumed for every stage. -/
theorem potentialSum_eq_first_near {scales : ℕ → ℝ}
    (hscales : Tendsto scales atTop atTop) {q : SpaceTime → ℝ}
    {A : ℕ → VelocityField} {w : SpaceTime}
    (hq : ContinuousAt q w) (hpos : 0 < q w)
    (hzero : ∀ j : ℕ, j ≠ 0 → A j =ᶠ[𝓝 w] fun _ => 0) :
    potentialSum scales q A =ᶠ[𝓝 w] cutStage scales q A 0 := by
  classical
  obtain ⟨N, hN⟩ := eventually_zero_tail hscales hq hpos A
  have hfinite : ∀ᶠ y in 𝓝 w, ∀ j ∈ (Finset.range N).erase 0, A j y = 0 :=
    (eventually_all_finset _).2 (fun j hj => hzero j (Finset.mem_erase.mp hj).1)
  filter_upwards [hN, hfinite] with y hlate hearly
  apply tsum_eq_single 0
  intro j hj
  by_cases hjN : j < N
  · have hjzero := hearly j (Finset.mem_erase.mpr ⟨hj, Finset.mem_range.mpr hjN⟩)
    simp only [cutStage, hjzero, smul_zero]
  · exact hlate j (Nat.le_of_not_gt hjN)

theorem physicalQ_origin {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {t : ℝ} (ht : t < 1) : physicalQ h (t, 0) = 1 - t := by
  change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, 0) = 1 - t
  have hq := SimilarityCoordinates.coordinateQ_spec
    (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1)
    (p := (1 - t, 0)) (sub_pos.mpr ht)
  simpa only [SimilarityCoordinates.forwardScalar, zero_pow (by norm_num : 2 ≠ 0),
    zero_mul, sub_zero] using hq.2

theorem physicalQ_origin_tendsto {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Tendsto (fun t : ℝ => physicalQ h (t, 0)) (𝓝[<] 1) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => 1 - t) (1 : ℝ) :=
      continuousAt_const.sub continuousAt_id
    simpa using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with t ht
  exact (physicalQ_origin hh hh1 ht).symm

end

end NavierStokes.AxisPreservation
