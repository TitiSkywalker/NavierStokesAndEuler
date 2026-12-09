module

public import Euler.EulerProof
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SizeOf
public import Init.Tactics
public import Init.TacticsExtra

@[expose] public section

/-!
# An actual global flow for a bounded, uniformly Lipschitz velocity

Existence is the proved global Picard theorem in `EulerPacketExistence`.
Uniqueness gives the two-time composition and inverse identities.  The
bounded velocity and Grönwall estimate will give joint continuity in both
times and the initial point.
-/

noncomputable section

open Set Function Metric
open scoped Topology NNReal

namespace EulerBoundedLipschitzFlow
open scoped Topology NNReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Data where
  velocity : ℝ → E → E
  continuous : Continuous (uncurry velocity)
  lipschitzConstant : ℝ≥0
  lipschitz : ∀ t, LipschitzWith lipschitzConstant (velocity t)
  speedBound : ℝ≥0
  speed : ∀ t x, ‖velocity t x‖ ≤ speedBound

namespace Data
open scoped Topology NNReal

variable {E} [CompleteSpace E] (V : Data E)

theorem curve_exists s x :
    ∃ α : ℝ → E, α s = x ∧ ∀ t, HasDerivAt α (V.velocity t (α t)) t := by
  have hc : Continuous (uncurry (fun t y => V.velocity (t+s) y)) :=
    V.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  obtain ⟨α, hα0, hα⟩ := EulerPacketExistence.exists_global_solution hc
    (fun t => V.lipschitz (t+s)) x
  refine ⟨fun t => α (t-s), by simpa using hα0, ?_⟩
  intro t
  simpa [comp_def, id_eq, sub_add_cancel, one_smul] using ((hα (t-s)).scomp t ((hasDerivAt_id t).sub_const s))

def flow (s t : ℝ) (x : E) : E := (V.curve_exists s x).choose t

@[simp] theorem flow_initial s x : V.flow s s x = x :=
  (V.curve_exists s x).choose_spec.1

theorem flow_hasDerivAt s t x :
    HasDerivAt (V.flow s · x) (V.velocity t (V.flow s t x)) t :=
  (V.curve_exists s x).choose_spec.2 t

theorem flow_continuous_time s x : Continuous (V.flow s · x) := continuous_iff_continuousAt.2 (fun t => (V.flow_hasDerivAt s t x).continuousAt)

theorem flow_unique s x α
    (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t) (hαs : α s = x) :
    α = fun t => V.flow s t x := by
  apply ODE_solution_unique_univ (v := V.velocity) (s := fun _ => univ)
    (t₀ := s) (fun t => (V.lipschitz t).lipschitzOnWith)
    (⟨hα ·, Set.mem_univ _⟩)
    (⟨V.flow_hasDerivAt s · x, Set.mem_univ _⟩)
  simpa [V.flow_initial] using hαs

theorem flow_cocycle r s t x :
    V.flow s t (V.flow r s x) = V.flow r t x := (congrFun (V.flow_unique s (V.flow r s x) (fun t => V.flow r t x)
      (fun t => V.flow_hasDerivAt r t x) rfl) t).symm

@[simp] theorem flow_inverse s t x :
    V.flow t s (V.flow s t x) = x := by
  rw [V.flow_cocycle, V.flow_initial]

theorem flow_lipschitz_time s x :
    LipschitzWith V.speedBound (V.flow s · x) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (V.flow_hasDerivAt s t x).differentiableAt)
  intro t
  rw [(V.flow_hasDerivAt s t x).deriv]
  exact_mod_cast V.speed t (V.flow s t x)

theorem flow_distance_initial s t x y :
    dist (V.flow s t x) (V.flow s t y) ≤
      dist x y * Real.exp (V.lipschitzConstant * |t-s|) := by
  simpa [V.flow_initial] using (fun (α β : ℝ → E)
      (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t)
      (hβ : ∀ t, HasDerivAt β (V.velocity t (β t)) t) (a b : ℝ) ↦ show dist (α b) (β b) ≤ dist (α a) (β a) * Real.exp (V.lipschitzConstant * |b-a|) by
      have hαc : Continuous α := continuous_iff_continuousAt.2 (fun t => (hα t).continuousAt)
      have hβc : Continuous β := continuous_iff_continuousAt.2 (fun t => (hβ t).continuousAt)
      by_cases hab : a ≤ b
      · have h := dist_le_of_trajectories_ODE V.lipschitz hαc.continuousOn
          (fun t _ => (hα t).hasDerivWithinAt) hβc.continuousOn
          (fun t _ => (hβ t).hasDerivWithinAt) (le_refl (dist (α a) (β a))) b ⟨hab, le_rfl⟩
        simpa [abs_of_nonneg (sub_nonneg.2 hab)] using h
      · have hba : b ≤ a := le_of_not_ge hab
        simpa [comp_apply, neg_neg, (show -b - (-a) = |b-a| by
            rw [abs_of_nonpos (sub_nonpos.2 hba)]
            ring)] using (dist_le_of_trajectories_ODE (fun t ↦ ((V.lipschitz (-t)).neg : LipschitzWith V.lipschitzConstant
            (-V.velocity (-t) ·)))
            (hαc.comp continuous_neg).continuousOn (fun t _ => ((fun t ↦ show HasDerivAt (fun r => α (-r)) (-V.velocity (-t) (α (-t))) t by
                simpa [comp_def, neg_smul, one_smul] using
                  (hα (-t)).scomp t (hasDerivAt_neg t)) t).hasDerivWithinAt)
            (hβc.comp continuous_neg).continuousOn (fun t _ => ((fun t ↦ show HasDerivAt (fun r => β (-r)) (-V.velocity (-t) (β (-t))) t by
                simpa [comp_def, neg_smul, one_smul] using
                  (hβ (-t)).scomp t (hasDerivAt_neg t)) t).hasDerivWithinAt)
            (le_refl (dist (α (-(-a))) (β (-(-a))))) (-b) ⟨by linarith, le_rfl⟩))
    (V.flow s · x) (V.flow s · y)
    (V.flow_hasDerivAt s · x) (V.flow_hasDerivAt s · y) s t

end Data

end EulerBoundedLipschitzFlow
