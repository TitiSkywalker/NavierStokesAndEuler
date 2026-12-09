module

public import Euler.OrdinaryQuadraticStability
public import Euler.OrdinaryH3Norms
public import Euler.OrdinaryEulerDifference
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! A regularized H³ norm of the actual Euler difference satisfies the
quadratic stability inequality. The regularization only removes the
square-root singularity at a vanishing difference. -/

noncomputable section

namespace EulerOrdinarySobolev

open Set Real MeasureTheory EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerVolterraConvolution
open scoped ContDiff

def stabilityConstant (M : ℝ) : ℝ := 1+1800*h3ProductConstant*(1+M)

theorem stabilityConstant_pos {M} (hM : 0 ≤ M) : 0 < stabilityConstant M := by
  have hC := h3ProductConstant_nonneg
  unfold stabilityConstant
  positivity

theorem regularized_energy_bound e ep M δ (he : 0 ≤ e) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hp : ep ≤ 3600*h3ProductConstant*(M+sqrt e)*e) :
    20*ep/sqrt (e+δ^2) ≤ stabilityConstant M*
      (40*sqrt (e+δ^2)+(40*sqrt (e+δ^2))^2) := by
  let s := sqrt (e+δ^2)
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  have hs2 : s^2=e+δ^2 := sq_sqrt (by positivity)
  have hC := h3ProductConstant_nonneg
  apply (show 20*ep/s ≤ 1800*h3ProductConstant*(M+40*s)*(40*s) by
      apply (div_le_iff₀ hs).2
      exact (mul_le_mul_of_nonneg_left (show ep ≤ 3600*h3ProductConstant*(M+40*s)*s^2 by
          apply hp.trans
          exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show sqrt e ≤ 40*s by
              have hl : sqrt e ≤ s := sqrt_le_sqrt (by linarith [sq_nonneg δ])
              linarith)) (by positivity)) (by linarith [sq_nonneg δ] : e ≤ s^2)
            he (by positivity)) (by norm_num : (0 : ℝ) ≤ 20)).trans_eq (by ring)).trans
  calc
    _ = (1800*h3ProductConstant)*((M+40*s)*(40*s)) := by ring
    _ ≤ (1800*h3ProductConstant)*((1+M)*(40*s+(40*s)^2)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM (sq_nonneg (40*s))] : (M+40*s)*(40*s) ≤ (1+M)*(40*s+(40*s)^2)) (by positivity)
    _ = (1800*h3ProductConstant*(1+M))*(40*s+(40*s)^2) := by ring
    _ ≤ stabilityConstant M*(40*s+(40*s)^2) :=
      mul_le_mul_of_nonneg_right (by unfold stabilityConstant; linarith)
        (add_nonneg (show 0 ≤ 40*s by positivity) (sq_nonneg _))

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T}

def normEnvelope (U V : Evolution T hT) (δ : ℝ) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => 40*sqrt (U.energyPath V t+δ^2),
    continuous_const.mul (((U.energyPath V).continuous.add continuous_const).sqrt)⟩

def envelopeDerivative (U V : Evolution T hT) (δ : ℝ) (t : Icc (0 : ℝ) T) : ℝ :=
  20*U.energyDerivative V t/sqrt (U.energyPath V t+δ^2)

theorem energyPath_nonneg (U V : Evolution T hT) t : 0 ≤ U.energyPath V t :=
  wordEnergy_nonneg 3 _

theorem normEnvelope_hasDerivWithinAt (U V : Evolution T hT) δ (hδ : 0 < δ)
    t :
    HasDerivWithinAt (extendPath T hT (U.normEnvelope V δ)) (U.envelopeDerivative V δ t)
      (Icc (0 : ℝ) T) t := by
  have he : extendPath T hT (U.energyPath V) t=U.energyPath V t := by
    simp [extendPath,projIcc_of_mem hT t.property]
  exact ((((U.energy_hasDerivWithinAt V t).add_const (δ^2)).sqrt (by
      simp [he]
      exact (show 0 < U.energyPath V t+δ^2 by nlinarith [U.energyPath_nonneg V t]).ne')).const_mul 40).congr_deriv (show 40*(U.energyDerivative V t/(2*sqrt (extendPath T hT (U.energyPath V) t+δ^2)))=
      U.envelopeDerivative V δ t by
      rw [he]
      unfold envelopeDerivative
      ring)

theorem envelopeDerivative_bound (U V : Evolution T hT) M δ
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hδ : 0 < δ) t :
    U.envelopeDerivative V δ t ≤ stabilityConstant M*
      (U.normEnvelope V δ t+(U.normEnvelope V δ t)^2) :=
  regularized_energy_bound _ _ M δ (U.energyPath_nonneg V t)
    (wordBound_nonneg (hM t)) hδ (U.energyDerivative_bound V M hM t)

theorem normEnvelope_majorizes (U V : Evolution T hT) δ t :
    tensorNorm 3 (U.difference V t) ≤ U.normEnvelope V δ t := by
  apply (tensorNorm_le_sqrt_energy _).trans
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))
    (by norm_num : (0 : ℝ) ≤ 40)

theorem normEnvelope_initial (U V : Evolution T hT) ε (hε : 0 < ε)
    (hinit : tensorNorm 3 (U.difference V ⟨0,le_rfl,hT⟩) ≤ ε) :
    U.normEnvelope V ε ⟨0,le_rfl,hT⟩ ≤ 320*ε := by
  have hb := energy_le_tensorNorm_sq (U.difference V ⟨0,le_rfl,hT⟩)
  have he := U.energyPath_nonneg V ⟨0,le_rfl,hT⟩
  have hp := pow_le_pow_left₀ (tensorNorm_nonneg 3 (U.difference V ⟨0,le_rfl,hT⟩)) hinit 2
  have hA := sq_sqrt (show 0 ≤ U.energyPath V ⟨0,le_rfl,hT⟩+ε^2 by positivity)
  have hr : sqrt (U.energyPath V ⟨0,le_rfl,hT⟩+ε^2) ≤ 8*ε := by
    change U.energyPath V ⟨0,le_rfl,hT⟩ ≤ _ at hb
    nlinarith only [sqrt_nonneg (U.energyPath V ⟨0,le_rfl,hT⟩+ε^2), hε, hinit, he, hp, hA, hb]
  change 40*sqrt _ ≤ 320*ε
  linarith

theorem h3_stability (U V : Evolution T hT) M ε
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hε : 0 < ε)
    (hinit : tensorNorm 3 (U.difference V ⟨0,le_rfl,hT⟩) ≤ ε)
    (hsmall : 640*ε*exp (3*stabilityConstant M*T) ≤ 1/2)
    t :
    tensorNorm 3 (U.difference V t) ≤ 640*ε*exp (3*stabilityConstant M*T) := by
  apply (U.normEnvelope_majorizes V ε t).trans
  exact (show U.normEnvelope V ε t ≤ 2*(320*ε)*exp (3*stabilityConstant M*T) by
      simpa [extendPath,projIcc_of_mem hT t.property] using (quadratic_stability_within
          (extendPath T hT (U.normEnvelope V ε))
          (fun r => U.envelopeDerivative V ε (projIcc 0 T hT r))
          (stabilityConstant M) (320*ε) T (stabilityConstant_pos (wordBound_nonneg (hM ⟨0,le_rfl,hT⟩))) (by positivity) hT
          (by linarith [hsmall]) (extendPath_continuous T hT (U.normEnvelope V ε)).continuousOn
          (by simpa [extendPath,projIcc_of_mem hT ⟨le_rfl,hT⟩] using U.normEnvelope_initial V ε hε hinit)
          (fun r hr => by
            simpa [projIcc_of_mem hT ⟨hr.1,hr.2.le⟩] using (U.normEnvelope_hasDerivWithinAt V ε hε ⟨r,hr.1,hr.2.le⟩))
          (fun r hr => by
            simpa [extendPath,projIcc_of_mem hT ⟨hr.1,hr.2.le⟩] using
              U.envelopeDerivative_bound V M ε hM hε ⟨r,hr.1,hr.2.le⟩)
          t t.property)).trans_eq (by ring)

end Evolution
end EulerOrdinarySobolev
