module

public import NavierStokes.SimilarityProfile
public import NavierStokes.DiagonalResidual
public import Aesop.BuiltinRules
public import Init.ByCases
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
public import Init.Tactics
open Real

@[expose] public section

/-!
# The actual similarity scale at the singular point

The coordinate solves `q - z^2 q^a = tau`. Its positive branch tends to zero
when `tau` and `z` tend to zero together. The value assigned outside the
positive-time domain is never used in this assertion.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.SimilarityApproach
open scoped Topology

open SimilarityCoordinates

noncomputable def upperScale (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * p.1 + (2 * p.2 ^ 2) ^ (1 - a)⁻¹

theorem coordinateQ_le_upperScale {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : 0 < p.1) : coordinateQ a p ≤ upperScale a p := by
  obtain ⟨hq, he⟩ := coordinateQ_spec ha ha1 hp
  have hd : 0 < 1 - a := sub_pos.2 ha1
  by_cases hB : coordinateQ a p ≤ 2 * p.1
  · exact hB.trans (le_add_of_nonneg_right (rpow_nonneg (by positivity) _ : 0 ≤ (2 * p.2 ^ 2) ^ (1 - a)⁻¹))
  · have hC : 2 * p.1 < coordinateQ a p := lt_of_not_ge hB
    have hA := rpow_le_rpow
      (rpow_nonneg hq.le (1 - a)) (show coordinateQ a p ^ (1 - a) < 2 * p.2 ^ 2 by
          apply (mul_lt_mul_iff_left₀ (rpow_pos_of_pos hq _ : 0 < coordinateQ a p ^ a)).1
          rw [mul_comm (coordinateQ a p ^ (1 - a)), (show coordinateQ a p ^ a * coordinateQ a p ^ (1 - a) =
        coordinateQ a p by rw [← rpow_add hq, (show a + (1 - a) = 1 by ring), rpow_one])]
          dsimp [forwardScalar] at he
          linarith).le (inv_pos.2 hd).le
    rw [rpow_rpow_inv hq.le hd.ne'] at hA
    exact hA.trans (le_add_of_nonneg_left (by positivity))

theorem upperScale_continuous {a} (ha1 : a < 1) : Continuous (upperScale a) := (continuous_const.mul continuous_fst).add
    ((continuous_rpow_const (inv_nonneg.2 (sub_nonneg.2 ha1.le))).comp
      (continuous_const.mul (continuous_snd.pow 2)))

@[simp] theorem upperScale_origin {a} (ha1 : a < 1) :
    upperScale a (0, 0) = 0 := by
  simp [upperScale, zero_rpow (inv_pos.2 (sub_pos.2 ha1)).ne']

/-- Joint approach; neither a fixed axial coordinate nor a prescribed path
is required. Positive time is required eventually. -/
theorem coordinateQ_tendsto_zero {α} {l} {tau z : α → ℝ}
    {a} (ha : 0 < a) (ha1 : a < 1)
    (htau : Tendsto tau l (𝓝 0)) (hz : Tendsto z l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < tau i) :
    Tendsto (fun i => coordinateQ a (tau i, z i)) l (𝓝 0) := by
  apply squeeze_zero' _ _ (show Tendsto (fun i => upperScale a (tau i, z i)) l (𝓝 0) by
      simpa [upperScale_origin ha1, Function.comp_def] using
        ((upperScale_continuous ha1).tendsto (0, 0)).comp (htau.prodMk_nhds hz))
  · filter_upwards [hpos] with i hi
    exact (coordinateQ_spec ha ha1 hi).1.le
  · filter_upwards [hpos] with i hi
    exact coordinateQ_le_upperScale ha ha1 hi

theorem physical_q_tendsto_zero {α} {l}
    {p : α → SimilarityProfile.PhysicalPoint} {h}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (ht : Tendsto (fun i => (p i).1) l (𝓝 1))
    (hz : Tendsto (fun i => (p i).2.2) l (𝓝 0))
    (hbefore : ∀ᶠ i in l, (p i).1 < 1) :
    Tendsto (fun i => SimilarityProfile.q h (p i)) l (𝓝 0) := by
  refine coordinateQ_tendsto_zero (by linarith) (by linarith) ?_ hz ?_
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ => (1 : ℝ)) l (𝓝 1)).sub ht
  · exact hbefore.mono (fun _ hi => sub_pos.2 hi)

/-- A proved positive-order estimate of an actual derivative gives its
zero limit once the actual scale has the joint limit above. -/
theorem jet_tendsto_zero {D V} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l} {q} {f : D → V} {m}
    (hjet : DiagonalResidual.JetRate l q f m 1)
    (hq : Tendsto q l (𝓝 0)) :
    Tendsto (iteratedFDeriv ℝ m f) l (𝓝 0) := by
  obtain ⟨C, _, hA⟩ := hjet
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (C * q ·) l (𝓝 0) by simpa using hq.const_mul C)
  exact hA.mono (fun x hx => by simpa [rpow_one] using hx)

end NavierStokes.SimilarityApproach
