module

public import Euler.PacketProfileBudget
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Euler.PacketCylinderBoundTransfer
public import Euler.PacketCylinderFieldWeight

@[expose] public section

/-! Time evaluation and constant extension preserve every genuine spatial
word bound. Restoring a time weight uses its value at that time, retaining
the source's initial alpha factor. -/

noncomputable section


open scoped ContDiff

namespace EulerContinuousTimeFreeze
open scoped ContDiff

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def freezePath (t : K) : C(K,E) →L[ℝ] C(K,E) :=
  (ContinuousLinearMap.const ℝ K).comp (ContinuousMap.evalCLM ℝ t)

omit [CompactSpace K] in
@[simp] theorem freezePath_apply (t s : K) (p : C(K,E)) : freezePath t p s = p t := rfl

end EulerContinuousTimeFreeze

namespace EulerPacketCylinderField.Field
open scoped ContDiff

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerLpCylinderTranslation
  EulerCylinderSmoothOrbit EulerCylinderSobolev EulerContinuousTimeFreeze EulerParameterWordGevrey
  EulerPacketProfileRecursion EulerContinuousTimeWeight

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

theorem freezePath_translate t (p : C(Icc (0 : ℝ) T,LiftL2 P))
    a :
    pathTranslate P a (freezePath t p) = freezePath t (pathTranslate P a p) := by
  apply ContinuousMap.ext
  intro s
  rfl

def freeze (G : Field P T raw) (t : Icc (0 : ℝ) T) :
    Field P T (fun z => raw (t,z.2)) :=
  ofLifted (freezePath t G.path)
    (by
      rw [(funext (freezePath_translate t G.path) : (fun a => pathTranslate P a (freezePath t G.path)) =
          freezePath t ∘ (fun a => pathTranslate P a G.path))]
      exact (freezePath t).contDiff.comp G.orbit)
    (fun _ => pointField P G.path G.orbit t)
    (fun _ => EulerMetricTransport.smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
    (fun _ => pointField_ae P G.path G.orbit t)
    (fun _ x θ => G.raw_eq t x θ)

@[simp] theorem freeze_path (G : Field P T raw) t :
    (G.freeze t).path = freezePath t G.path := rfl

theorem WordBound.freeze {G : Field P T raw} {q d} {R A}
    (hG : G.WordBound q R A d) t :
    (G.freeze t).WordBound q R A d := by
  intro n
  rw [(funext (freezePath_translate t G.path) : (fun a => pathTranslate P a (G.freeze t).path) =
      freezePath t ∘ (fun a => pathTranslate P a G.path))]
  have hm := mul_le_mul_of_nonneg_right (show ‖freezePath (E := LiftL2 P) t‖ ≤ 1 by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro p
      simp only [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg p)).2
      intro s
      exact p.norm_coe_le_norm t) (block_nonneg standardDirection q (fun a => pathTranslate P a G.path) n 0 : 0 ≤ block standardDirection q
      (fun a => pathTranslate P a G.path) n 0)
  simp only [one_mul] at hm
  exact (block_comp_clm_le standardDirection q
      (freezePath (E := LiftL2 P) t)
      (fun a => pathTranslate P a G.path) G.orbit n 0).trans (hm.trans (hG n))

theorem freeze_normalized_restore (G : Field P T raw) hT
    g hg t :
    (G.freeze t).path = (((G.normalized hT g hg).freeze t).smul (g t)).path := by
  apply ContinuousMap.ext
  intro s
  change G.path t = g t • ((g t)⁻¹ • G.path t)
  simp only [smul_smul, mul_inv_cancel₀ (ne_of_gt (hg t)), one_smul]

theorem WordBound.freeze_normalized {G : Field P T raw} {q d} {R A}
    hT g hg
    (hG : (G.normalized hT g hg).WordBound q R A d) t :
    (G.freeze t).WordBound q R (g t*A) d := by
  have h := (hG.freeze t).smul (g t)
  rw [abs_of_pos (hg t)] at h
  exact h.of_path_eq (G.freeze t) (G.freeze_normalized_restore hT g hg t)

end EulerPacketCylinderField.Field

namespace EulerPacketCylinderField.ProfileBudget
open scoped ContDiff

open Set EulerPacketProfileRecursion EulerPacketTimeProfile EulerPacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set EulerSmoothLimit.Space}
  {a : Profile} {G : ProfileRegularity P T hT support a}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} {p : ℕ}

theorem high_freeze (hG : ProfileBudget G S R p) t :
    (G.high.freeze t).WordBound 6 R (S.high p t) (highShift p) := by grind [mul_one, hG.high.freeze_normalized, S.high_pos]

theorem corrector_freeze (hG : ProfileBudget G S R p) t :
    (G.corrector.freeze t).WordBound 6 R (S.high p t) (highShift p) := by grind [mul_one, hG.corrector.freeze_normalized, S.high_pos]

theorem mean_freeze (hG : ProfileBudget G S R p) t :
    (G.mean.freeze t).WordBound 6 R (S.mean p t) (meanShift p) := by grind [mul_one, hG.mean.freeze_normalized, S.mean_pos]

end EulerPacketCylinderField.ProfileBudget
