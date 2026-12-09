module

public import Euler.TransversePacketAmplitude
public import Euler.TransversePacketPrimaryHomogeneity
public import Aesop.BuiltinRules
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Homogeneity restores a common arbitrary envelope for genuine forcing
and initial data, without adding either envelope to the radius guards. -/

noncomputable section

namespace EulerTransversePacketProvider

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerLpCylinderPaths EulerPacketProfileRecursion EulerContinuousTimeWeight
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {ι : Type*} [Fintype ι]

theorem pair_amplitude_bound
    (S : ∀ {r : VectorField}, Forcing P D r → InitialData P D → C(Icc (0 : ℝ) D.T,LiftL2 P))
    (hs : ∀ {r} (G : Forcing P D r) (I : InitialData P D),
      ContDiff ℝ ∞ (fun a => pathTranslate P a (S G I)))
    (hm : ∀ {r r'} (G : Forcing P D r) (H : Forcing P D r') (I J : InitialData P D) (a : ℝ),
      H.path = a • G.path → J.value = a • I.value → S H J = a • S G I)
    (g : C(Icc (0 : ℝ) D.T,ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ {r} (G : Forcing P D r) (I : InitialData P D),
      (∀ n, block directions q (fun a => pathTranslate P a
        (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ majorant R d n) →
      (∀ n, block directions q (fun a => translate P a (I.value : CylinderL2 P U)) n 0 ≤ majorant R d n) →
      ∀ n, block directions q (fun a => pathTranslate P a (normalize g hg (S G I))) n 0 ≤ C*majorant R e n)
    {r : VectorField} (G : Forcing P D r) (I : InitialData P D) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a => pathTranslate P a
      (normalize g hg (HistoryData.forcingPath G))) n 0 ≤ A*majorant R d n)
    (hi : ∀ n, block directions q (fun a => translate P a (I.value : CylinderL2 P U)) n 0 ≤ A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a => pathTranslate P a (normalize g hg (S G I))) n 0 ≤
      (C*A)*majorant R e n := by
  by_cases hz : A = 0
  · have hf := value_zero_of_block_zero_bound directions q
          (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath G))) 0
          (by simpa only [hz,zero_mul] using hb 0)
    rw [(show pathTranslate P 0 (normalize g hg (HistoryData.forcingPath G)) =
        normalize g hg (HistoryData.forcingPath G) by
        apply ContinuousMap.ext
        intro t
        exact translate_zero P _)] at hf
    have hinitial := value_zero_of_block_zero_bound directions q
      (fun a => translate P a (I.value : CylinderL2 P U)) 0
      (by simpa only [hz,zero_mul] using hi 0)
    rw [translate_zero] at hinitial
    simp only [(show S G I = 0 by
        simpa only [zero_smul] using (hm G G I I 0 ((show G.path = 0 by
              have he := congrArg (projectPath P D.support D.support_measurable) (show HistoryData.forcingPath G = 0 by
                  have he := congrArg (weight g) hf
                  simp only [weight_normalize, map_zero] at he
                  exact he)
              simp only [project_include, map_zero] at he
              exact he).trans (zero_smul ℝ G.path).symm)
            ((Subtype.ext hinitial : I.value = 0).trans (zero_smul ℝ I.value).symm))),map_zero,block_zero_function,hz,mul_zero,zero_mul,le_refl]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    let H := G.smul A⁻¹
    let J := I.smul A⁻¹
    exact (block_restore_bound directions q
      (fun a => pathTranslate P a (normalize g hg (S H J)))
      (fun a => pathTranslate P a (normalize g hg (S G I)))
      (normalize_orbit_contDiff P g hg (S H J) (hs H J)) A hA
      (fun a => by rw [(show S G I = A • S H J by rw [hm G H I J A⁻¹ rfl rfl,smul_smul,mul_inv_cancel₀ hz,one_smul]),map_smul,map_smul]) R C e n 0
      (hunit H J (fun (j : ℕ) ↦ show block directions q (fun a => pathTranslate P a
        (normalize g hg (HistoryData.forcingPath H))) j 0 ≤ majorant R d j by
          rw [(show (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath H))) =
              fun a => A⁻¹ • pathTranslate P a (normalize g hg (HistoryData.forcingPath G)) by
              funext a
              rw [(show HistoryData.forcingPath H = A⁻¹ • HistoryData.forcingPath G by
                  change includePath P D.support D.support_measurable (A⁻¹ • G.path) = _
                  simp only [map_smul]),map_smul,map_smul])]
          simpa only [one_mul] using block_normalize_bound directions q
            (fun a => pathTranslate P a (normalize g hg (HistoryData.forcingPath G)))
            (normalize_orbit_contDiff P g hg _ G.path_orbit) A hApos R 1 d j 0
            (by simpa only [one_mul] using hb j)) (fun (j : ℕ) ↦ show block directions q
        (fun a => translate P a (J.value : CylinderL2 P U)) j 0 ≤ majorant R d j by
          rw [(show (fun a => translate P a (J.value : CylinderL2 P U)) =
              fun a => A⁻¹ • translate P a (I.value : CylinderL2 P U) by
              funext a
              change translate P a (A⁻¹ • (I.value : CylinderL2 P U)) = _
              rw [map_smul])]
          simpa only [one_mul] using block_normalize_bound directions q
            (fun a => translate P a (I.value : CylinderL2 P U)) I.orbit A hApos R 1 d j 0
            (by simpa only [one_mul] using hi j)) n)).trans_eq (by ring)

end EulerTransversePacketProvider
