module

public import NavierStokes.ExtendedHeatedOutgoing
public import NavierStokes.TerminalCone
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# A common scheduled profile below caller-supplied parameter bounds

The reset coefficient bound is selected before lambda. The caller's lambda
cap is intersected with the existing reset and energy thresholds before any
profile is constructed. The actual core is then fixed before choosing h.
-/

noncomputable section

namespace NavierStokes.ScheduledProfileChoice

open OutgoingProfile (Profile)
open ExtendedHeatedOutgoing (ScheduleBounds)

/-- This number depends on the already fixed core and an additional caller
height bound. It is chosen before the terminal exponent h. -/
noncomputable def heightCap (core : OutgoingSchedule.Parameters) (extra : ℝ) : ℝ :=
  min (core.lam / 4)
    (min extra (min (1 / 1000) (min (1 / 4) (1 / (1 + TerminalCone.releaseBudget core)))))

/-- The common lambda and all height caps are fixed before h and before the
actual reset/Profile. The additional cap may impose the outgoing-cone height
bound; the built-in caps also give the axis and terminal requirements. -/
theorem exists_scheduled_family_below P m (hP : 0 < P) (hm : 0 < m)
    (cap : ℝ → ℝ) (hcap : ∀ K, 0 < K → 0 < cap K)
    (extraHeight : OutgoingSchedule.Parameters → ℝ)
    (hextra : ∀ core, 0 < extraHeight core) :
    ∃ (K B H : ℝ) (core : OutgoingSchedule.Parameters),
      0 < K ∧ 0 < B ∧ 0 < H ∧ core.P = P ∧ core.m = m ∧
      core.wait = 60 * Real.log (1 / core.lam) ∧
      core.lam < cap K ∧ core.lam < 1 / 120 ∧
      2 * H < core.lam ∧ H ≤ extraHeight core ∧ H ≤ 1 / 1000 ∧
      ∀ h, 0 < h → h ≤ H →
        ∃ F, F.data.core = core ∧ F.data.h = h ∧ F.coefficientBound = K ∧
          ScheduleBounds F ∧ OutgoingProfile.Specification F B ∧ TerminalCone.SmallTail F.data := by
  obtain ⟨K, B, core, hK, hB, hcP, hcm, hS, hL, hC, hf⟩ :=
    (show ∃ (K B : ℝ) (core : OutgoingSchedule.Parameters),
   0 < K ∧ 0 < B ∧ core.P = P ∧ core.m = m ∧
   core.wait = 60 * Real.log (1 / core.lam) ∧
   core.lam < cap K ∧ core.lam < 1 / 120 ∧
   ∀ h, 0 < h → 2 * h < core.lam →
   ∃ F, F.data.core = core ∧ F.data.h = h ∧ F.coefficientBound = K ∧
   ScheduleBounds F ∧ OutgoingProfile.Specification F B by
        obtain ⟨resetLam, K, hE, hK, hO⟩ := UniformAngularReset.exists_scheduled_reset
        obtain ⟨delta, hM, hQ⟩ := PulseAmplitude.exists_rate_threshold
          (CorrectedPulseAmplitude.combinedConstant P m K)
        let lam₀ := min (cap K) (min resetLam (min delta (1 / 120 : ℝ)))
        have hI : 0 < lam₀ := lt_min (hcap K hK) (lt_min hE (lt_min hM (by norm_num)))
        let lam := lam₀ / 2
        have hN : 0 < lam := half_pos hI
        have hD : lam < lam₀ := half_lt_self hI
        have hA : lam < min resetLam (min delta (1 / 120 : ℝ)) :=
          hD.trans_le (min_le_right _ _)
        have hC : lam < 1 / 120 := hA.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        let core := OutgoingSchedule.paperParameters P m lam hP hm hN (by linarith)
        refine ⟨K, 128 * CorrectedPulseAmplitude.combinedConstant P m K, core, hK,
          mul_pos (by norm_num) (CorrectedPulseAmplitude.combinedConstant_pos hP m K hK),
          rfl, rfl, rfl, (hD.trans_le (min_le_left _ _) : lam < cap K), hC, ?_⟩
        intro h hh hR
        let d : OutgoingTail.TailData := ⟨core, h, hh, hR⟩
        obtain ⟨r⟩ := hO d (hA.trans_le (min_le_left _ _) : lam < resetLam)
        let F : Profile := ⟨d, K, r⟩
        have b : ScheduleBounds F := {
          coefficient_pos := hK
          lambda_small := hC.le
          wait_eq := rfl
          scale_small := hQ lam hN (hA.trans_le ((min_le_right _ _).trans (min_le_left _ _)) : lam < delta) }
        exact ⟨F, rfl, rfl, rfl, b, b.specification⟩)
  have hb := (fun core extra ↦ show 2 * heightCap core extra < core.lam ∧ heightCap core extra ≤ extra ∧
        heightCap core extra ≤ 1 / 1000 ∧ heightCap core extra ≤ 1 / 4 ∧
        heightCap core extra ≤ 1 / (1 + TerminalCone.releaseBudget core) by
      have hl : heightCap core extra ≤ core.lam / 4 := min_le_left _ _
      have hr : heightCap core extra ≤
          min extra (min (1 / 1000) (min (1 / 4) (1 / (1 + TerminalCone.releaseBudget core)))) := min_le_right _ _
      have hA := hr.trans (min_le_right _ _)
      have hJ := hA.trans (min_le_right _ _)
      exact ⟨by linarith [core.lam_pos], hr.trans (min_le_left _ _),
        hA.trans (min_le_left _ _), hJ.trans (min_le_left _ _), hJ.trans (min_le_right _ _)⟩) core (extraHeight core)
  refine ⟨K, B, heightCap core (extraHeight core), core, hK, hB,
    (fun core {extra : ℝ} (he : 0 < extra) ↦ show 0 < heightCap core extra by
        have hb := TerminalCone.releaseBudget_nonneg core
        exact lt_min (div_pos core.lam_pos (by norm_num))
          (lt_min he (lt_min (by norm_num) (lt_min (by norm_num) (by positivity))))) core (hextra core), hcP, hcm, hS, hL, hC,
    hb.1, hb.2.1, hb.2.2.1, ?_⟩
  intro h hh hH
  obtain ⟨F, hG, hh', hK', hs, hF⟩ := hf h hh ((mul_le_mul_of_nonneg_left hH (by norm_num)).trans_lt hb.1 : 2 * h < core.lam)
  refine ⟨F, hG, hh', hK', hs, hF, ?_⟩
  unfold TerminalCone.SmallTail
  rw [hG, hh']
  exact ⟨hH.trans hb.2.2.2.1, hH.trans hb.2.2.2.2⟩

end NavierStokes.ScheduledProfileChoice
