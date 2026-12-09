module

public import NavierStokes.ParametricHeatTail
public import NavierStokes.TerminalCompensation
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
open Real

@[expose] public section

/-!
# Terminal compensation for genuinely parameter-dependent debts

The physical heat parameter is `1-η²`. This module retains its contribution
to the debt derivative. Smoothness at the ends of a compact parameter range
is relative smoothness; all endpoint derivatives are actual `derivWithin`.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped BigOperators ContDiff Topology
open NavierStokes.TerminalCompensation

namespace NavierStokes.ParametricTerminalCompensation
open scoped BigOperators ContDiff Topology

noncomputable def FirstJetWithinBound (P : Patch) (a : ℝ → ℝ) (c : ℝ → Coeff)
    (S : Set ℝ) (η L : ℝ) : Prop :=
  ∀ x : ℝ, |a η * correction P (c η) x| ≤ L ∧
    |a η * deriv (correction P (c η)) x| ≤ L ∧
    |derivWithin (fun θ => a θ * correction P (c θ) x) S η| ≤ L

theorem FirstJetWithinBound.mono {P} {a} {c}
    {S} {η L M} (h : FirstJetWithinBound P a c S η L) (hLM : L ≤ M) :
    FirstJetWithinBound P a c S η M := by
  intro x
  exact ⟨(h x).1.trans hLM, (h x).2.1.trans hLM, (h x).2.2.trans hLM⟩

theorem compact_amplitude_within_bounds {S} (hS : IsCompact S)
    (huniq : UniqueDiffOn ℝ S) {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a S)
    (hpos : ∀ η ∈ S, 0 < a η) :
    ∃ D : ℝ, 0 < D ∧ ∀ η ∈ S,
      ‖amplitudeFactors (a η)‖ ≤ D ∧
      ‖derivWithin (fun θ => amplitudeFactors (a θ)) S η‖ ≤ D ∧
      |a η| ≤ D ∧ |derivWithin a S η| ≤ D := by
  have hF := amplitudeFactors_contDiffOn ha hpos
  have hFd : ContDiffOn ℝ ∞ (derivWithin (fun θ => amplitudeFactors (a θ)) S) S :=
    hF.derivWithin huniq (by simp)
  have had : ContDiffOn ℝ ∞ (derivWithin a S) S := ha.derivWithin huniq (by simp)
  obtain ⟨B₀, hb₀⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨B₁, hb₁⟩ := hS.exists_bound_of_continuousOn hFd.continuousOn
  obtain ⟨B₂, hb₂⟩ := hS.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨B₃, hb₃⟩ := hS.exists_bound_of_continuousOn had.continuousOn
  let D : ℝ := 1 + |B₀| + |B₁| + |B₂| + |B₃|
  have hD₀ : B₀ ≤ D := by dsimp [D]; linarith [le_abs_self B₀, abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃]
  have hD₁ : B₁ ≤ D := by dsimp [D]; linarith [le_abs_self B₁, abs_nonneg B₀, abs_nonneg B₂, abs_nonneg B₃]
  have hD₂ : B₂ ≤ D := by dsimp [D]; linarith [le_abs_self B₂, abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₃]
  have hD₃ : B₃ ≤ D := by dsimp [D]; linarith [le_abs_self B₃, abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₂]
  refine ⟨D, by dsimp [D]; positivity, fun η hη => ⟨(hb₀ η hη).trans hD₀,
    (hb₁ η hη).trans hD₁, ?_, ?_⟩⟩
  · exact (hb₂ η hη).trans hD₂
  · exact (hb₃ η hη).trans hD₃

/-- Change from the heat-switch normalization to a patch at radius `q*K`. -/
noncomputable def radiusRatioCLM (q : ℝ) : Coeff →L[ℝ] Coeff :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![v 0, v 1 / q, v 2 / (q * sqrt q)]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [Pi.add_apply, add_div]
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc] }

theorem scaledDebt_radiusRatio q K (hq : 0 < q) d :
    scaledDebt (q * K) d = radiusRatioCLM q (scaledDebt K d) := by
  ext i
  fin_cases i
  · rfl
  · change d 1 / (q * K) = (d 1 / K) / q
    rw [div_div, mul_comm K q]
  · change d 2 / (q * K * sqrt (2 * (q * K))) =
      (d 2 / (K * sqrt (2 * K))) / (q * sqrt q)
    rw [show 2 * (q * K) = q * (2 * K) by ring, sqrt_mul hq.le, div_div]
    congr 1
    ring

/-- Input may be normalized at the heat switch itself; the proved ratio map
transports both required bounds to the reserved patch. -/
theorem exists_compensation_for_switch_family P lam (hlam : 0 ≤ lam)
    q (hq : 0 < q) {S} (hS : IsCompact S) (huniq : UniqueDiffOn ℝ S)
    a (ha : ContDiffOn ℝ ∞ a S) (hpos : ∀ η ∈ S, 0 < a η)
    (d : ℝ → ℝ → Coeff) B (hB : 0 < B)
    (hreg : ∀ K : ℝ, 1 ≤ K → ContDiffOn ℝ ∞ (fun η => scaledDebt K (d K η)) S)
    (hbound : ∀ K : ℝ, 1 ≤ K → ∀ η ∈ S,
      ‖scaledDebt K (d K η)‖ ≤ B / K ∧
      ‖derivWithin (fun θ => scaledDebt K (d K θ)) S η‖ ≤ B / K) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 < C ∧ ∀ K : ℝ, K₀ ≤ K →
      ∃ c : ℝ → Coeff, ContDiffOn ℝ ∞ c S ∧ ∀ η ∈ S,
        physicalMoments P lam (q * K) (a η) (c η) + d K η = 0 ∧
        ‖c η‖ ≤ C / K ∧ ‖derivWithin c S η‖ ≤ C / K ∧
        FirstJetWithinBound P a c S η (C / K) ∧
        ∀ X : ℝ, 0 < X → 0 < physicalProfile P lam (q * K) (a η) (c η) X := by
  obtain ⟨Bq, hBq, hO⟩ : ∃ Bq : ℝ, 0 < Bq ∧ ∀ K : ℝ, 1 ≤ K →
      ContDiffOn ℝ ∞ (fun η => scaledDebt (q * K) (d K η)) S ∧
      ∀ η ∈ S, ‖scaledDebt (q * K) (d K η)‖ ≤ Bq / K ∧
        ‖derivWithin (fun θ => scaledDebt (q * K) (d K θ)) S η‖ ≤ Bq / K := by
    let L : Coeff →L[ℝ] Coeff := radiusRatioCLM q
    let C : ℝ := ‖L‖ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hLC : ‖L‖ ≤ C := by dsimp [C]; linarith
    refine ⟨C * B, mul_pos hC hB, ?_⟩
    intro K hK
    rw [(funext fun η => scaledDebt_radiusRatio q K hq (d K η) : (fun η => scaledDebt (q * K) (d K η)) =
        (fun η => L (scaledDebt K (d K η))))]
    refine ⟨L.contDiff.comp_contDiffOn (hreg K hK), ?_⟩
    intro η hη
    have hP : ∀ v : Coeff, ‖L v‖ ≤ C * ‖v‖ := fun v =>
      (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hLC (norm_nonneg v))
    constructor
    · rw [scaledDebt_radiusRatio q K hq]
      exact (hP _).trans
        (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (hbound K hK η hη).1 hC.le)
    have radiusRatio_derivWithin (q : ℝ) {S : Set ℝ} {v : ℝ → Coeff} {η : ℝ}
        (huniq : UniqueDiffWithinAt ℝ S η) (hv : DifferentiableWithinAt ℝ v S η) :
        derivWithin (fun θ => radiusRatioCLM q (v θ)) S η =
          radiusRatioCLM q (derivWithin v S η) := ((radiusRatioCLM q).hasFDerivAt.comp_hasDerivWithinAt η hv.hasDerivWithinAt).derivWithin huniq
    · rw [radiusRatio_derivWithin q (huniq η hη)
        (((hreg K hK) η hη).differentiableWithinAt (by simp))]
      exact (hP _).trans
        (by simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (hbound K hK η hη).2 hC.le)
  exact (fun (P : Patch) (lam : ℝ) (hlam : 0 ≤ lam)
      (q : ℝ) (hq : 0 < q) {S : Set ℝ} (hS : IsCompact S) (huniq : UniqueDiffOn ℝ S)
      (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a S) (hpos : ∀ η ∈ S, 0 < a η)
      (d : ℝ → ℝ → Coeff) (B : ℝ) (hB : 0 < B)
      (hreg : ∀ K : ℝ, 1 ≤ K → ContDiffOn ℝ ∞ (fun η => scaledDebt (q * K) (d K η)) S)
      (hbound : ∀ K : ℝ, 1 ≤ K → ∀ η ∈ S,
        ‖scaledDebt (q * K) (d K η)‖ ≤ B / K ∧
        ‖derivWithin (fun θ => scaledDebt (q * K) (d K θ)) S η‖ ≤ B / K) ↦ show ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 < C ∧ ∀ K : ℝ, K₀ ≤ K →
        ∃ c : ℝ → Coeff, ContDiffOn ℝ ∞ c S ∧ ∀ η ∈ S,
          physicalMoments P lam (q * K) (a η) (c η) + d K η = 0 ∧
          ‖c η‖ ≤ C / K ∧ ‖derivWithin c S η‖ ≤ C / K ∧
          FirstJetWithinBound P a c S η (C / K) ∧
          ∀ X : ℝ, 0 < X → 0 < physicalProfile P lam (q * K) (a η) (c η) X by
      obtain ⟨ε, C₁, hε, hC₁, hW⟩ : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ v : ℝ → Coeff,
      ContDiffOn ℝ ∞ v S → (∀ η ∈ S, ‖v η‖ < ε) →
      ∃ c : ℝ → Coeff, ContDiffOn ℝ ∞ c S ∧ ∀ η ∈ S,
        momentMap P lam (c η) = amplitudeDebt (a η) (v η) ∧
        ‖c η‖ ≤ C * ‖v η‖ ∧
        ‖derivWithin c S η‖ ≤ C * (‖v η‖ + ‖derivWithin v S η‖) ∧
        FirstJetWithinBound P a c S η (C * (‖v η‖ + ‖derivWithin v S η‖)) ∧
        ∀ x : ℝ, 0 < x → 0 < a η * (baseProfile lam x + correction P (c η) x) := by
        obtain ⟨g, ε₀, C₀, hε₀, hC₀, hg, hg0, hA⟩ := exists_normalized_compensation P lam hlam
        obtain ⟨D, hD, hE⟩ := compact_amplitude_within_bounds hS huniq ha hpos
        obtain ⟨J, hJ, hA2⟩ := correction_first_jet_bound P
        let B : ℝ := C₀ * D
        let T : ℝ := D * B + D * (J * B)
        let C : ℝ := 1 + B + T
        have hB : 0 < B := mul_pos hC₀ hD
        have hT : 0 < T := by dsimp [T]; positivity
        have hC : 0 < C := by dsimp [C]; positivity
        have hBC : B ≤ C := by dsimp [C]; linarith
        have hTC : T ≤ C := by dsimp [C]; linarith
        have hA0 : D * B ≤ C := by dsimp [T] at hTC; linarith [mul_pos hD (mul_pos hJ hB)]
        refine ⟨ε₀ / D, C, div_pos hε₀ hD, hC, ?_⟩
        intro v hv hR
        let d : ℝ → Coeff := fun η => amplitudeDebt (a η) (v η)
        have hd : ContDiffOn ℝ ∞ d S := (fun {S : Set ℝ} {a : ℝ → ℝ} {v : ℝ → Coeff}
            (ha : ContDiffOn ℝ ∞ a S) (hpos : ∀ η ∈ S, 0 < a η) (hv : ContDiffOn ℝ ∞ v S) ↦ (((amplitudeFactors_contDiffOn ha hpos).mul hv).neg : ContDiffOn ℝ ∞ (fun η => amplitudeDebt (a η) (v η)) S)) ha hpos hv
        have hF : ∀ η ∈ S, ‖d η‖ ≤ D * ‖v η‖ ∧
            ‖derivWithin d S η‖ ≤ D * (‖v η‖ + ‖derivWithin v S η‖) := by
          intro η hη
          exact (fun {S : Set ℝ} (huniq : UniqueDiffOn ℝ S)
            {a : ℝ → ℝ} {v : ℝ → Coeff} (ha : ContDiffOn ℝ ∞ a S)
            (hpos : ∀ η ∈ S, 0 < a η) (hv : ContDiffOn ℝ ∞ v S)
            {D : ℝ} (hD : ∀ η ∈ S, ‖amplitudeFactors (a η)‖ ≤ D ∧
              ‖derivWithin (fun θ => amplitudeFactors (a θ)) S η‖ ≤ D)
            {η : ℝ} (hη : η ∈ S) ↦ show ‖amplitudeDebt (a η) (v η)‖ ≤ D * ‖v η‖ ∧
              ‖derivWithin (fun θ => amplitudeDebt (a θ) (v θ)) S η‖ ≤
                D * (‖v η‖ + ‖derivWithin v S η‖) by
              have hv' : DifferentiableWithinAt ℝ v S η :=
                (hv η hη).differentiableWithinAt (by simp)
              constructor
              · dsimp [amplitudeDebt]
                rw [norm_neg]
                exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hD η hη).1 (norm_nonneg _))
              have amplitudeDebt_variable_derivWithin {S : Set ℝ} {a : ℝ → ℝ} {v : ℝ → Coeff}
                  {η : ℝ} (huniq : UniqueDiffWithinAt ℝ S η)
                  (ha : DifferentiableWithinAt ℝ (fun θ => amplitudeFactors (a θ)) S η)
                  (hv : DifferentiableWithinAt ℝ v S η) :
                  derivWithin (fun θ => amplitudeDebt (a θ) (v θ)) S η =
                    -(derivWithin (fun θ => amplitudeFactors (a θ)) S η * v η +
                      amplitudeFactors (a η) * derivWithin v S η) := ((ha.hasDerivWithinAt.mul hv.hasDerivWithinAt).neg).derivWithin huniq
              · rw [amplitudeDebt_variable_derivWithin (huniq η hη) (((amplitudeFactors_contDiffOn ha hpos) η hη).differentiableWithinAt (by simp) : DifferentiableWithinAt ℝ (fun θ => amplitudeFactors (a θ)) S η) hv', norm_neg]
                calc
                  _ ≤ ‖derivWithin (fun θ => amplitudeFactors (a θ)) S η * v η‖ +
                      ‖amplitudeFactors (a η) * derivWithin v S η‖ := norm_add_le _ _
                  _ ≤ D * ‖v η‖ + D * ‖derivWithin v S η‖ := add_le_add
                      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hD η hη).2 (norm_nonneg _)))
                      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hD η hη).1 (norm_nonneg _)))
                  _ = _ := by ring) huniq ha hpos hv
            (fun θ hθ => ⟨(hE θ hθ).1, (hE θ hθ).2.1⟩) hη
        have hU : MapsTo d S (Metric.ball (0 : Coeff) ε₀) := by
          intro η hη
          change dist (d η) 0 < ε₀
          rw [dist_zero_right]
          apply (hF η hη).1.trans_lt
          have ht := (lt_div_iff₀ hD).1 (hR η hη)
          simpa [mul_comm] using ht
        let c : ℝ → Coeff := g ∘ d
        have hc : ContDiffOn ℝ ∞ c S := hg.comp hd hU
        refine ⟨c, hc, ?_⟩
        intro η hη
        let N : ℝ := ‖v η‖ + ‖derivWithin v S η‖
        have hN : 0 ≤ N := add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hvN : ‖v η‖ ≤ N := le_add_of_nonneg_right (norm_nonneg _)
        have hm : d η ∈ Metric.ball (0 : Coeff) ε₀ := hU hη
        have hA1 : DifferentiableWithinAt ℝ d S η := (hd η hη).differentiableWithinAt (by simp)
        have hZ : DifferentiableWithinAt ℝ c S η := (hc η hη).differentiableWithinAt (by simp)
        have hH : ‖derivWithin c S η‖ ≤ B * N := by
          apply ((fun {g : Coeff → Coeff} {ε C : ℝ}
            (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 ε))
            (hbound : ∀ v ∈ Metric.ball (0 : Coeff) ε, ‖fderiv ℝ g v‖ ≤ C)
            {S : Set ℝ} {d : ℝ → Coeff} {η : ℝ} (huniq : UniqueDiffWithinAt ℝ S η)
            (hd : DifferentiableWithinAt ℝ d S η) (hV : d η ∈ Metric.ball (0 : Coeff) ε) ↦ show ‖derivWithin (g ∘ d) S η‖ ≤ C * ‖derivWithin d S η‖ by
              rw [(((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hV)).differentiableAt
                  (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp_hasDerivWithinAt η hd.hasDerivWithinAt).derivWithin huniq]
              exact ((fderiv ℝ g (d η)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hbound (d η) hV) (norm_nonneg _))) hg (fun w hw => (hA w hw).2.2.1)
            (huniq η hη) hA1 hm).trans
          simpa [B, N, mul_assoc] using mul_le_mul_of_nonneg_left (hF η hη).2 hC₀.le
        have hI : ∀ x, |correction P (c η) x| ≤ B * ‖v η‖ ∧
            |deriv (correction P (c η)) x| ≤ B * ‖v η‖ := by
          intro x
          have hb : C₀ * ‖d η‖ ≤ B * ‖v η‖ := by grind [mul_assoc, mul_le_mul_of_nonneg_left]
          exact ⟨((hA (d η) hm).2.2.2 x).1.1.trans hb,
            ((hA (d η) hm).2.2.2 x).1.2.trans hb⟩
        refine ⟨(hA (d η) hm).1,
          (show ‖c η‖ ≤ B * ‖v η‖ by
              exact ((hA (d η) hm).2.1).trans
                (by simpa [B, mul_assoc] using mul_le_mul_of_nonneg_left (hF η hη).1 hC₀.le)).trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _)),
          hH.trans (mul_le_mul_of_nonneg_right hBC hN), ?_, ?_⟩
        · intro x
          have ha₀ : |a η| ≤ D := (hE η hη).2.2.1
          have ha₁ : |derivWithin a S η| ≤ D := (hE η hη).2.2.2
          have hQ : (D * B) * ‖v η‖ ≤ C * N :=
            (mul_le_mul_of_nonneg_right hA0 (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hvN hC.le)
          refine ⟨(show |a η * correction P (c η) x| ≤ (D * B) * ‖v η‖ by
              rw [abs_mul]
              exact (mul_le_mul ha₀ (hI x).1 (abs_nonneg _) hD.le).trans_eq (by ring)).trans hQ, (show |a η * deriv (correction P (c η)) x| ≤ (D * B) * ‖v η‖ by
              rw [abs_mul]
              exact (mul_le_mul ha₀ (hI x).2 (abs_nonneg _) hD.le).trans_eq (by ring)).trans hQ, ?_⟩
          have hY : DifferentiableWithinAt ℝ a S η := (ha η hη).differentiableWithinAt (by simp)
          have hfd : HasDerivWithinAt (fun θ => correction P (c θ) x)
              (correction P (derivWithin c S η) x) S η :=
            (correctionCLM P x).hasFDerivAt.comp_hasDerivWithinAt η hZ.hasDerivWithinAt
          rw [(hY.hasDerivWithinAt.fun_mul hfd).derivWithin (huniq η hη)]
          calc
            _ ≤ |derivWithin a S η * correction P (c η) x| +
                |a η * correction P (derivWithin c S η) x| := abs_add_le _ _
            _ ≤ D * (B * ‖v η‖) + D * ((J * B) * N) := by
              simp [abs_mul]
              exact add_le_add (mul_le_mul ha₁ (hI x).1 (abs_nonneg _) hD.le)
                (mul_le_mul ha₀ (show |correction P (derivWithin c S η) x| ≤ (J * B) * N by
                    exact ((hA2 (derivWithin c S η) x).1).trans
                      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hH hJ.le)) (abs_nonneg _) hD.le)
            _ ≤ D * (B * N) + D * ((J * B) * N) := by
              apply add_le_add_left
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvN hB.le) hD.le
            _ = T * N := by dsimp [T]; ring
            _ ≤ C * N := mul_le_mul_of_nonneg_right hTC hN
        · intro x hx
          exact mul_pos (hpos η hη) (((hA (d η) hm).2.2.2 x).2 hx)
      let K₀ : ℝ := max 1 (1 + B / ε)
      have hK₀ : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨K₀, 2 * C₁ * B, hK₀, by positivity, ?_⟩
      intro K hM
      have hG : 1 ≤ K := (le_max_left _ _).trans hM
      have hK : 0 < K := lt_of_lt_of_le zero_lt_one hG
      have hqK : 0 < q * K := mul_pos hq hK
      let v : ℝ → Coeff := fun η => scaledDebt (q * K) (d K η)
      obtain ⟨c, hc, hA⟩ := hW v (hreg K hG)
        (fun η hη => ((hbound K hG η hη).1).trans_lt (show B / K < ε by
            apply (div_lt_iff₀ hK).2
            simpa [mul_comm] using ((div_lt_iff₀ hε).1 (show B / ε < K by
                have ht := (le_max_right 1 (1 + B / ε)).trans hM
                linarith))))
      refine ⟨c, hc, ?_⟩
      intro η hη
      have hs := hA η hη
      have hv : ‖v η‖ ≤ B / K := (hbound K hG η hη).1
      have hvd : ‖derivWithin v S η‖ ≤ B / K := (hbound K hG η hη).2
      have hL : C₁ * (‖v η‖ + ‖derivWithin v S η‖) ≤ 2 * C₁ * B / K := by
        calc
          _ ≤ C₁ * (B / K + B / K) := mul_le_mul_of_nonneg_left (add_le_add hv hvd) hC₁.le
          _ = _ := by ring
      refine ⟨physicalMoments_cancel P lam (q * K) (a η) hqK (hpos η hη) (c η) (d K η) (show momentMap P lam (c η) = normalizedDebt (q * K) (a η) (d K η) by
          rw [normalizedDebt_eq]
          exact hs.1),
        hs.2.1.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC₁.le).trans hL : C₁ * ‖v η‖ ≤ 2 * C₁ * B / K), hs.2.2.1.trans hL, hs.2.2.2.1.mono hL, ?_⟩
      intro X hX
      exact hs.2.2.2.2 (X / (q * K)) (div_pos hX hqK)) P lam hlam q hq hS huniq a ha hpos d Bq hBq
    (fun K hK => (hO K hK).1) (fun K hK => (hO K hK).2)

theorem angular_scaling_bound {K B u} (hK : 0 < K) (hB : 0 ≤ B)
    (hu : |u| ≤ B * sqrt K) : |u / (K * sqrt (2 * K))| ≤ B / K := by
  have hA : 0 < K * sqrt (2 * K) := mul_pos hK (sqrt_pos.2 (by positivity) : 0 < sqrt (2 * K))
  rw [abs_div, abs_of_pos hA]
  apply (div_le_iff₀ hA).2
  calc
    |u| ≤ B * sqrt K := hu
    _ ≤ B * sqrt (2 * K) := mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (by linarith)) hB
    _ = (B / K) * (K * sqrt (2 * K)) := by field_simp

theorem scaled_triple_norm_bound {K B p e i} (hK : 0 < K) (hB : 0 ≤ B)
    (hp : |p| ≤ B / K) (he : |e| ≤ B) (hi : |i| ≤ B * sqrt K) :
    ‖scaledDebt K ![p, e, i]‖ ≤ B / K := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hB hK.le)).2
  intro j
  fin_cases j
  · exact hp
  · change |e / K| ≤ B / K
    rw [abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right he hK.le
  · exact angular_scaling_bound hK hB hi

/-- The actual three physical debts use the diffusion parameter `1-η²`. -/
noncomputable def physicalDebt (T : OutgoingTail.TailData) (K η : ℝ) : Coeff :=
  ![ParametricHeatTail.physicalPressure T K η,
    ParametricHeatTail.physicalEnergy T K η,
    ParametricHeatTail.physicalAngular T K η]

end NavierStokes.ParametricTerminalCompensation
