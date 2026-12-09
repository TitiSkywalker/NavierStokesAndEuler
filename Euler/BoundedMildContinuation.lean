module

public import Euler.QuadraticMildPasting
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Genuine finite-time continuation of actual viscous mild solutions from an a priori Sobolev bound. -/

noncomputable section

namespace EulerBoundedMildContinuation

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerVolterraConvolution
  EulerUniformHeatLocal EulerQuadraticSource EulerTimePathGluing EulerQuadraticMildPasting
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- An actual uniform Sobolev bound on partial solutions yields a genuine solution on the whole prescribed interval.
The continuation is constructed by finitely many actual local heat solves and exact nonlinear pasting. -/
theorem exists_global_mild_of_bound (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (R : ℝ) (hR : 0 ≤ R) (u₀ : SobolevSpace period (q+1)) (hu₀ : ‖u₀‖ ≤ R)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (hbound : ∀ (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S)
      (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))),
      (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) → ‖u‖ ≤ R) :
    ∃ u : C(Icc (0 : ℝ) S, SobolevSpace period (q+1)),
      ‖u‖ ≤ R ∧ u ⟨0,le_rfl,hS.le⟩ = u₀ ∧
        ∀ t, u t = quadraticDuhamel period ν hν hS.le le_rfl C u₀ u t := by
  obtain ⟨δ,hδ,_,hlocal⟩ := exists_uniform_restart_time period q ν hν S hS R hR C
  obtain ⟨n,hn⟩ := exists_nat_ge (S/δ)
  obtain ⟨a,ha,haS,hgrid,u,hsol⟩ := (show ∀ n : ℕ, ∃ (a : ℝ) (ha : 0 ≤ a) (haS : a ≤ S),
      min ((n : ℝ)*δ) S ≤ a ∧
      ∃ u : C(Icc (0 : ℝ) a, SobolevSpace period (q+1)),
        ∀ t, u t = quadraticDuhamel period ν hν ha haS C u₀ u t by
      intro n
      induction n with
      | zero =>
        obtain ⟨u,_,_,hsol⟩ := hlocal 0 0 le_rfl le_rfl (by linarith) hδ.le u₀ hu₀
        refine ⟨0,le_rfl,hS.le,?_,u,?_⟩
        · simpa only [Nat.cast_zero,zero_mul] using min_le_left (0 : ℝ) S
        · apply (quadratic_mild_window_iff period ν hν le_rfl hS.le C u₀ u).2
          exact hsol
      | succ n ih =>
        obtain ⟨a,ha,haS,hgrid,u,hsolu⟩ := ih
        let b := min δ (S-a)
        have hb : 0 ≤ b := le_min hδ.le (sub_nonneg.2 haS)
        have habS : a+b ≤ S := by have h := min_le_right δ (S-a); dsimp [b]; linarith
        obtain ⟨v,_,hv0,hsolv⟩ := hlocal a b ha hb habS (min_le_left _ _ : b ≤ δ) (u ⟨a,ha,le_rfl⟩) ((u.norm_coe_le_norm _).trans (hbound a ha haS u hsolu) : ‖u ⟨a,ha,le_rfl⟩‖ ≤ R)
        let w := gluePath a b ha hb u v hv0.symm
        exact ⟨a+b,add_nonneg ha hb,habS,(fun (S δ a : ℝ) (hδ : 0 ≤ δ) (n : ℕ)
        (hgrid : min ((n : ℝ)*δ) S ≤ a) ↦ show min (((n+1 : ℕ) : ℝ)*δ) S ≤ a+min δ (S-a) by
            rw [(fun (a δ S : ℝ) ↦ show a+min δ (S-a) = min (a+δ) S by
                by_cases h : δ ≤ S-a
                · rw [min_eq_left h, min_eq_left (by linarith : a+δ ≤ S)]
                · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith : S ≤ a+δ)]
                  ring)]
            apply le_min
            · by_cases hn : (n : ℝ)*δ ≤ S
              · have hna : (n : ℝ)*δ ≤ a := by simpa only [min_eq_left hn] using hgrid
                apply (min_le_left _ _).trans
                push_cast
                linarith only [hna]
              · have hSa : S ≤ a := by simpa only [min_eq_right (le_of_not_ge hn)] using hgrid
                exact (min_le_right _ _).trans (by linarith)
            · exact min_le_right _ _) S δ a hδ.le n hgrid,w,(glue_quadratic_mild period ν hν C a b ha hb haS habS u v hv0.symm u₀ hsolu hsolv)⟩) n
  have he : a = S := le_antisymm haS (show S ≤ a by simpa only [min_eq_right ((div_le_iff₀ hδ).1 hn : S ≤ (n : ℝ)*δ)] using hgrid)
  subst a
  refine ⟨u,hbound S ha haS u hsol,?_,hsol⟩
  simpa only [quadraticDuhamel,mul_zero,Real.toNNReal_zero,heatOperator_zero,intervalIntegral.integral_same,add_zero] using (hsol ⟨0,le_rfl,hS.le⟩)

end EulerBoundedMildContinuation
