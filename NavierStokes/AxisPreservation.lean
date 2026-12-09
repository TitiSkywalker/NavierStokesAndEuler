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
theorem potentialSum_eq_first_near {scales}
    (hscales : Tendsto scales atTop atTop) {q}
    {A : ℕ → VelocityField} {w}
    (hq : ContinuousAt q w) (hpos : 0 < q w)
    (hzero : ∀ j, j ≠ 0 → A j =ᶠ[𝓝 w] fun _ => 0) :
    potentialSum scales q A =ᶠ[𝓝 w] cutStage scales q A 0 := by
  obtain ⟨N, hN⟩ := eventually_zero_tail hscales hq hpos A
  filter_upwards [hN, ((eventually_all_finset _).2 (fun j hj => hzero j (Finset.mem_erase.1 hj).1) : ∀ᶠ y in 𝓝 w, ∀ j ∈ (Finset.range N).erase 0, A j y = 0)] with y hA hB
  apply tsum_eq_single 0
  intro j hj
  by_cases hjN : j < N
  · simp_all [cutStage, smul_zero, Finset.mem_erase, Finset.mem_range]
  · exact hA j (Nat.le_of_not_gt hjN)

theorem physicalQ_origin_tendsto {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Tendsto (fun t => physicalQ h (t, 0)) (𝓝[<] 1) (𝓝 0) := by
  apply (show Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) by
      have hc : ContinuousAt (fun t => 1 - t) (1 : ℝ) :=
        continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Iio 1))).congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with t ht
  exact ((fun {h : ℝ} hh (hh1 : h < 1 / 2)
      {t : ℝ} (ht : t < 1) ↦ show physicalQ h (t, 0) = 1 - t by
      change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, 0) = 1 - t
      simpa [SimilarityCoordinates.forwardScalar, zero_pow (by norm_num : 2 ≠ 0),
        zero_mul, sub_zero] using (SimilarityCoordinates.coordinateQ_spec
            (by linarith : 0 < 2 * h) (by linarith : 2 * h < 1)
            (p := (1 - t, 0)) (sub_pos.2 ht)).2) hh hh1 ht).symm

end

end NavierStokes.AxisPreservation
