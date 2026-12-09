module

public import Euler.PacketScaledRay
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude

@[expose] public section

/-! Exact transfer of relative propagation to physical time and its actual profile. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set

def scaledTime (t₀ a ε t : ℝ) : ℝ := (a/ε)*(t-t₀)

def physicalProfile (Z : ℝ → ℝ) (t₀ a ε t : ℝ) : ℝ := Z (scaledTime t₀ a ε t)

theorem physicalTime_scaledTime {t₀ a ε t} (ha : a ≠ 0) (hε : ε ≠ 0) :
    physicalTime t₀ a ε (scaledTime t₀ a ε t) = t := by
  unfold physicalTime scaledTime
  field_simp
  ring

theorem scaledTime_strictMono {t₀ a ε} (ha : 0 < a) (hε : 0 < ε) :
    StrictMono (scaledTime t₀ a ε) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hst t₀) (div_pos ha hε)

theorem scaledTime_mem {t₀ a ε T t} (ha : 0 < a) (hε : 0 < ε)
    (ht : t ∈ Icc t₀ (physicalTime t₀ a ε T)) :
    scaledTime t₀ a ε t ∈ Icc 0 T := by
  have hm := (scaledTime_strictMono (t₀ := t₀) ha hε).monotone
  have hl := hm ht.1
  have hr := hm ht.2
  simp [scaledTime, sub_self, mul_zero] at hl
  rw [(fun {t₀ a ε τ : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) ↦ show scaledTime t₀ a ε (physicalTime t₀ a ε τ) = τ by
      unfold physicalTime scaledTime
      field_simp
      ring) (ne_of_gt ha) (ne_of_gt hε)] at hr
  exact ⟨hl, hr⟩

theorem physicalProfile_continuousOn {Z} {t₀ a ε T}
    (ha : 0 < a) (hε : 0 < ε) (hZ : ContinuousOn Z (Icc 0 T)) :
    ContinuousOn (physicalProfile Z t₀ a ε) (Icc t₀ (physicalTime t₀ a ε T)) := by
  apply hZ.comp
  · unfold scaledTime
    fun_prop
  · intro t ht
    exact scaledTime_mem ha hε ht

theorem physicalProfile_positive {Z} {t₀ a ε T}
    (ha : 0 < a) (hε : 0 < ε) (hZ : ∀ t ∈ Icc 0 T, 0 < Z t) :
    ∀ t ∈ Icc t₀ (physicalTime t₀ a ε T), 0 < physicalProfile Z t₀ a ε t := by
  intro t ht
  exact hZ _ (scaledTime_mem ha hε ht)

/-- This is only the exact change of the time variable in an already
proved propagator estimate; its profile ratio is preserved. -/
theorem physical_propagation_of_scaled {E} [NormedAddCommGroup E]
    (w : ℝ → E) Z {t₀ a ε T C}
    (ha : 0 < a) (hε : 0 < ε)
    (hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖w (physicalTime t₀ a ε t)‖ ≤ C*(Z t/Z s)*‖w (physicalTime t₀ a ε s)‖) :
    ∀ s t, s ∈ Icc t₀ (physicalTime t₀ a ε T) →
      t ∈ Icc t₀ (physicalTime t₀ a ε T) → s ≤ t →
      ‖w t‖ ≤ C*(physicalProfile Z t₀ a ε t/physicalProfile Z t₀ a ε s)*‖w s‖ := by
  intro s t hs ht hst
  simpa [physicalTime_scaledTime (ne_of_gt ha) (ne_of_gt hε), physicalProfile] using (hbound _ _ (scaledTime_mem ha hε hs).1 ((scaledTime_strictMono (t₀ := t₀) ha hε).monotone hst) (scaledTime_mem ha hε ht).2)

end EulerPacketMovingFrame
