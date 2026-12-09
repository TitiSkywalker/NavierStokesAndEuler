module

public import NavierStokes.OutgoingCone
public import NavierStokes.MatchingDebtBounds
public import NavierStokes.ScheduledProfileChoice
public import Aesop.BuiltinRules
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf
public import Init.Tactics
open Classical

@[expose] public section

/-!
# One prepared outgoing profile and arbitrarily late nominal matching

The reset bound precedes the outgoing exponent, the height bounds precede
the actual height, and the natural-axis choices use this same profile.
The clean cone below belongs to the unedited outgoing profile. Identification
with the complete edited nominal stress is a separate construction.
-/

noncomputable section

namespace NavierStokes.PreparedOutgoing

open Set Filter OutgoingProfile

/-- Data obtained from the actual schedule construction, with a clean cone
available at all sufficiently late matching radii. -/
structure PreparedProfile where
  profile : Profile
  bound : ℝ
  bound_pos : 0 < bound
  specification : Specification profile bound
  schedule : ExtendedHeatedOutgoing.ScheduleBounds profile
  terminal : TerminalCone.SmallTail profile.data
  amplitude_lower : 2 ≤ profile.data.core.P
  height_upper : profile.data.h ≤ 1 / 1000
  clean : ∀ left, left ≤ 0 →
    ∃ R0, 0 < R0 ∧ ∀ R, R0 < R → OutgoingCone.ProfileCleanCone profile R left

/-- Select the reset bound and exponent together, respecting the clean-cone
cap before constructing the profile. No existing exponent is changed later. -/
theorem exists_prepared : Nonempty PreparedProfile := by
  obtain ⟨M, hM, hI⟩ := OutgoingCone.exists_ordered_profile_cone
  let P : ℝ := max 2 (OutgoingEntranceCone.amplitudeThreshold M)
  have hP2 : 2 ≤ P := le_max_left _ _
  let caps := hI M le_rfl P (le_max_right _ _ : OutgoingEntranceCone.amplitudeThreshold M ≤ P)
  let cap : ℝ → ℝ := fun K =>
    if hK : 0 < K then choose (caps K hK) else 1
  obtain ⟨K, B, H, core, hK, hB, hH, hcP, hcm, hL, hN, _hsmall,
      _h2H, hG, hE, hF⟩ :=
    ScheduledProfileChoice.exists_scheduled_family_below P M (lt_of_lt_of_le (by norm_num) hP2 : 0 < P) hM cap (show ∀ K, 0 < K → 0 < cap K by
        intro K hK
        dsimp [cap]
        rw [dite_eq_left hK]
        exact (choose_spec (caps K hK)).1)
      (fun core => OutgoingCone.heightThreshold M core.lam)
      (fun core => OutgoingCone.heightThreshold_pos M core.lam_pos)
  obtain ⟨F, hA, hh, hFK, hC, hJ, hD⟩ := hF H hH le_rfl
  have hFP : F.data.core.P = P := by rw [hA, hcP]
  exact ⟨{
    profile := F
    bound := B
    bound_pos := hB
    specification := hJ
    schedule := hC
    terminal := hD
    amplitude_lower := by rw [hFP]; exact hP2
    height_upper := by rw [hh]; exact hE
    clean := ((choose_spec (caps K hK)).2 F hFP (show F.data.core.m = M by rw [hA, hcm]) hFK (show F.data.core.wait = 60 * Real.log (1 / F.data.core.lam) by
        rw [hA]
        exact hL) (show F.data.core.lam < choose (caps K hK) by
        rw [hA]
        simpa [cap, dite_eq_left hK] using hN) (show F.data.h ≤ OutgoingCone.heightThreshold M F.data.core.lam by
        rw [hh, hA]
        exact hG)) }⟩

end NavierStokes.PreparedOutgoing
