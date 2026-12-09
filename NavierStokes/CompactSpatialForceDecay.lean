module

public import NavierStokes.ComparatorBridge
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# Space-time decay from compact spatial and future time support

Unlike the periodic force bound, these estimates use one compact subset of
Euclidean space. They bound the full one-sided space-time derivative tensors,
including time zero, and allow every real decay exponent.
-/

noncomputable section

namespace NavierStokes.CompactSpatialForceDecay

open Set Filter Function ProblemStatement
open scoped ContDiff Topology

/-- A single spatial support set works at every physical time. -/
def SupportedIn (K : Set Space) (f : VelocityField) : Prop :=
  ∀ t, 0 ≤ t → ∀ x, x ∉ K → f (t, x) = 0

theorem jet_zero_outside {K} (hK : IsClosed K) {f}
    (hf : SupportedIn K f) m {t} (ht : 0 ≤ t) {x} (hx : x ∉ K) :
    iteratedFDerivWithin ℝ m f futureDomain (t, x) = 0 := by
  simpa using (show f =ᶠ[𝓝[futureDomain] (t, x)] (fun _ => 0) by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hx : {z | z.2 ∉ K} ∈ 𝓝 (t, x)), self_mem_nhdsWithin] with z hz hd
      exact hf z.1 hd.1 z.2 hz).iteratedFDerivWithin_eq (hf t ht x hx) m (𝕜 := ℝ)

theorem forceConditionDecay {S} (hS : IsCompact S) {f : VelocityField}
    (hf : ContDiffOn ℝ ∞ f futureDomain) (hs : SupportedIn S f)
    (htime : CompactFutureTimeSupport f) :
    Comparator.ForceConditionDecay (ComparatorBridge.toComparator f) := by
  refine ⟨⟨ComparatorBridge.toComparator_smooth hf⟩, ?_⟩
  intro m K
  obtain ⟨C, _, hb⟩ := (fun {S : Set Space} hS {f : VelocityField}
      (hf : ContDiffOn ℝ ∞ f futureDomain) (hs : SupportedIn S f)
      (htime : CompactFutureTimeSupport f) m (K : ℝ) ↦ show ∃ C, 0 < C ∧ ∀ t, 0 ≤ t → ∀ x,
        ‖iteratedFDerivWithin ℝ m f futureDomain (t, x)‖ ≤ C / (1 + ‖x‖ + t) ^ K by
      obtain ⟨T, hT, hz⟩ := htime
      let J := iteratedFDerivWithin ℝ m f futureDomain
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
        ((((hf.continuousOn_iteratedFDerivWithin
            (ENat.natCast_lt_of_coe_top_le_withTop le_rfl m).le
            ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ) : ContinuousOn J futureDomain).mono (fun _ h => ⟨h.1.1, mem_univ _⟩ : Icc (0 : ℝ) (T + 1) ×ˢ S ⊆ futureDomain)).norm).mul (show ContinuousOn (fun z => (1 + ‖z.2‖ + z.1) ^ K)
          (Icc (0 : ℝ) (T + 1) ×ˢ S) by
            apply ((continuous_const.add continuous_snd.norm).add continuous_fst).continuousOn.rpow_const
            intro z hz
            left
            change 1 + ‖z.2‖ + z.1 ≠ 0
            have htz : 0 ≤ z.1 := hz.1.1
            exact ne_of_gt (by linarith [norm_nonneg z.2])))
      refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
      intro t ht x
      have hp : 0 < (1 + ‖x‖ + t) ^ K := Real.rpow_pos_of_pos (by positivity) K
      by_cases hx : x ∈ S
      · by_cases htt : t ≤ T + 1
        · apply (le_div_iff₀ hp).2
          exact (le_abs_self _).trans ((hM (t, x) ⟨⟨ht, htt⟩, hx⟩).trans (le_max_left _ _))
        · rw [(fun {f : VelocityField} {T : ℝ}
          (hf : ∀ t : ℝ, T ≤ t → ∀ x : Space, f (t, x) = 0)
          m {t : ℝ} (ht : T < t) x ↦ show iteratedFDerivWithin ℝ m f futureDomain (t, x) = 0 by
            simpa using (show f =ᶠ[𝓝[futureDomain] (t, x)] (fun _ => 0) by
                filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds ht : {z | T < z.1} ∈ 𝓝 (t, x))] with z hz
                exact hf z.1 hz.le z.2).iteratedFDerivWithin_eq (hf t ht.le x) m (𝕜 := ℝ)) hz m (by linarith) x, norm_zero]
          exact le_of_lt (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hp)
      · rw [jet_zero_outside hS.isClosed hs m ht hx, norm_zero]
        exact le_of_lt (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hp)) hS hf hs htime m K
  refine ⟨C, ?_⟩
  intro x t ht
  rw [ComparatorBridge.toComparator_jet_norm f m x ht]
  exact hb t ht x

end NavierStokes.CompactSpatialForceDecay
