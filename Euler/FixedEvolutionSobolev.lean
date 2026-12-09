module

public import Euler.MeanPathLpBlocks
public import Euler.TimeH1SobolevReconstruction
public import Euler.TimeLpAccelerationSobolev
public import Euler.ContinuousAccelerationSobolev
public import Euler.TransverseFixedSobolev
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Euler.PacketMajorantShift
open Real

@[expose] public section

/-!
# Same-radius history acceleration and time trace

The true fixed-Sobolev inverse estimate passes through the actual Gram
acceleration and bounded H¹ reconstruction. For continuous forcing the
continuous Gram formula gives the time-uniform acceleration as well.
All input and output external radii are identical.
-/

noncomputable section

namespace EulerFixedEvolutionSobolev

open Set ContinuousLinearMap InnerProductSpace EulerTimeLp EulerVolterraConvolution
  EulerTransverseFixedSobolev EulerTransverseFixedEvolution EulerTimeLpAccelerationSobolev
  EulerTimeLpGramSobolev EulerTimeH1Reconstruction EulerTimeH1SobolevReconstruction
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

def traceCost (T : ℝ) : ℝ := T⁻¹*sqrt T+2*sqrt T

theorem traceCost_nonneg T (hT : 0 ≤ T) : 0 ≤ traceCost T := by
  unfold traceCost
  positivity

theorem weak_radius_bounds ι [Fintype ι] q T Rc C₀ C₁ CH c Cf R
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
    (hR : 2*blockCost ι q T Rc C₀ C₁ CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R) :
    1 ≤ R ∧ sobolevCoefficientRadius ι Rc ≤ R := by
  have hM := blockCost_one_le ι q T Rc C₀ C₁ CH c Cf hT hRc hC₀ hC₁ hCH hCf
  have hA := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  constructor
  · nlinarith
  · nlinarith only [hRc, hR, hM, hA]

variable {X U E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → X) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T,U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c*‖v‖^2 ≤ ‖Q x t v‖^2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v,v⟫_ℝ ≤ K*‖v‖^2)
  (hsmall : K*(T^2/2) ≤ 1/2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁) (hH : ContDiff ℝ ∞ H)
  (Rc C₀ C₁ CH Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCH : 0 ≤ CH) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀*majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁*majorant Rc 0 n)
  (hbH : ∀ n x, ‖iteratedFDeriv ℝ n H x‖ ≤ CH*majorant Rc 0 n)
  (hRweak : 2*blockCost ι q T Rc C₀ C₁ CH c Cf*(sobolevCoefficientRadius ι Rc+1) ≤ R)
  (hRstrong : 2*gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1)*
    (sobolevCoefficientRadius ι Rc+1) ≤ R)

include hdir hQ hQ₁ hH hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong

/-- Actual L² acceleration has the second shift, in the same fixed Hq block. -/
theorem accelerationLp_block_gevrey f (hf : ContDiff ℝ ∞ f) d
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) n x :
    block directions q (fun y => accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+2) n := by
  let v := fun y => velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  obtain ⟨hR1,hA⟩ := weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak
  exact solution_block_bound directions hdir q T hT Q Q₁ c hc hLower f v hQ hQ₁ hf (velocityLp_contDiff T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH f hf : ContDiff ℝ ∞ v)
    Rc R C₀ C₁ Cf 1 hRc hA hC₀ hC₁ hCf zero_le_one hRstrong hbQ hbQ₁ (d+1) (fun (k y) ↦ (((hfb k y).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d+1) k (by omega)) hCf)) : block directions q f k y ≤ Cf*majorant R (d+1) k)) (fun (k y) ↦ show block directions q v k y ≤ 1*majorant R (d+1) k by
        simpa [one_mul] using velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
          c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
          hbQ hbQ₁ hbH hRweak f hf d hfb k y) n x

/-- The actual H¹ representative has a uniform-time block estimate with
the explicit time-trace cost, and no new external-radius factor. -/
theorem velocityPath_block_gevrey (hTpos : 0 < T)
    f (hf : ContDiff ℝ ∞ f) d
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) n x :
    block directions q (fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ traceCost T*majorant R (d+2) n := by
  let v := fun y => velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  let a := fun y => accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  change block directions q (fun y => reconstruction T hTpos.le (v y,a y)) n x ≤
    traceCost T*majorant R (d+2) n
  simpa [mul_one,traceCost] using (reconstruction_block_gevrey directions q T hTpos v a (velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
      K hK hPotential hsmall hQ hQ₁ hH f hf : ContDiff ℝ ∞ v) (accelerationLp_contDiff T hT Q Q₁ H c hc hLower hd
      K hK hPotential hsmall hQ hQ₁ hH f hf : ContDiff ℝ ∞ a) R 1 1 (d+2) (fun (k y) ↦ show block directions q v k y ≤ 1*majorant R (d+2) k by
      simpa [one_mul] using (velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
          c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
          hbQ hbQ₁ hbH hRweak f hf d hfb k y).trans (majorant_mono_shift R ((weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak).1) (d+1) (d+2) k (by omega))) (fun (k y) ↦ show block directions q a k y ≤ 1*majorant R (d+2) k by
      simpa [one_mul] using accelerationLp_block_gevrey directions hdir q T hT Q Q₁ H
        c hc hLower hd K hK hPotential hsmall hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf
        hbQ hbQ₁ hbH hRweak hRstrong f hf d hfb k y) n x)

/-- A bounded continuous-time forcing family enters the actual time-L² space
with no amplitude loss on a source interval of length at most one. -/
theorem continuousVelocity_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    f (hf : ContDiff ℝ ∞ f) d
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) n x :
    block directions q (fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (pathLp T hT (f y))) n x ≤ traceCost T*majorant R (d+2) n := by
  let flp := fun y => pathLp T hT (f y)
  have hb (k y) : block directions q flp k y ≤ Cf*majorant R d k :=
    (block_comp_clm_le directions q (pathLpOperator (E := E) T hT) f hf k y).trans
      ((mul_le_mul_of_nonneg_right ((EulerMeanTimeContinuousTranslation.pathLpOperator_norm_sqrt T hT).trans (show sqrt T ≤ 1 by simpa using sqrt_le_sqrt hT1) : ‖pathLpOperator (E := E) T hT‖ ≤ 1) (block_nonneg directions q f k y)).trans
        (by simpa [one_mul] using hfb k y))
  exact velocityPath_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
    hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hTpos flp ((pathLpOperator (E := E) T hT).contDiff.comp hf : ContDiff ℝ ∞ flp) d hb n x

/-- The genuine continuous Gram acceleration has the third shift; its norm
includes the endpoint needed for gluing the first-order evolution. -/
theorem classicalAcceleration_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    (hRuniform : 2*gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost T))*
      (sobolevCoefficientRadius ι Rc+1) ≤ R)
    f (hf : ContDiff ℝ ∞ f) d
    (hfb : ∀ n x, block directions q f n x ≤ Cf*majorant R d n) n x :
    block directions q (fun y => classicalAcceleration T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d+3) n := by
  let v := fun y => velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (pathLp T hT (f y))
  obtain ⟨hR1,hA⟩ := weak_radius_bounds ι q T Rc C₀ C₁ CH c Cf R hT hRc hC₀ hC₁ hCH hCf hRweak
  exact EulerContinuousAccelerationSobolev.acceleration_block_bound directions hdir q T Q Q₁ c hc hLower v f
    hQ hQ₁ (continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd
        K hK hPotential hsmall hQ hQ₁ hH f hf : ContDiff ℝ ∞ v) hf Rc R C₀ C₁ Cf (traceCost T) hRc hA hC₀ hC₁ hCf (traceCost_nonneg T hT)
    hRuniform hbQ hbQ₁ (d+2) (fun (k y) ↦ (((hfb k y).trans (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d+2) k (by omega)) hCf)) : block directions q f k y ≤ Cf*majorant R (d+2) k)) (fun (k y) ↦ (continuousVelocity_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK hPotential hsmall
        hQ hQ₁ hH Rc C₀ C₁ CH Cf R hRc hC₀ hC₁ hCH hCf hbQ hbQ₁ hbH hRweak hRstrong hTpos hT1 f hf d hfb k y : block directions q v k y ≤ traceCost T*majorant R (d+2) k)) n x

end EulerFixedEvolutionSobolev
