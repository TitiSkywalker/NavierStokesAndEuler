module

public import Euler.FrameWronskian
public import Euler.CurlMatrixSymmetry
public import Euler.PacketPressureSymmetry
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Zero initial vorticity remains zero along every genuine finite-stage
particle trajectory. The proof uses the conserved antisymmetric pairing
of the particle frame and its time derivative. -/

noncomputable section

namespace EulerParentPacketFrames.Evolution

open Set InnerProductSpace EulerSmoothLimit EulerMeanBoundary EulerVectorCalculus EulerMeanCutoffCurl
  EulerVolterraConvolution EulerPacketCofactor Euler.ComparatorBridge
open scoped ContDiff

variable {A : Parent} (E : Evolution A)

/-- This statement needs only the actual parent Euler evolution, with no
additional Sobolev regularity or support hypotheses. -/
theorem curl_eq_zero_along_position a
    (hzero : vectorCurl (fun x => E.velocity (0,x)) a = 0)
    (t : Icc (0 : ℝ) A.T) :
    vectorCurl (fun x => E.velocity (t,x)) (A.position t a) = 0 := by
  have hA : A.ell • (A.ell⁻¹ • a) = a := by
    rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  have hB := (fun x
   (hzero : (A.strain.field A.zeroTime x).IsSymmetric) ↦ show (A.strain.field t x).IsSymmetric by
      let F : ℝ → EndSpace := fun r => A.frame.field (projIcc 0 A.T A.T_pos.le r) x
      let G : ℝ → EndSpace := fun r => A.first.field (projIcc 0 A.T A.T_pos.le r) x
      let H : ℝ → EndSpace := fun r => A.second.field (projIcc 0 A.T A.T_pos.le r) x
      let B : ℝ → EndSpace := fun r => A.curvature.field (projIcc 0 A.T A.T_pos.le r) x
      let S : ℝ → EndSpace := fun r => A.strain.field (projIcc 0 A.T A.T_pos.le r) x
      let J : ℝ → EndSpace := fun r => A.inverse.field (projIcc 0 A.T A.T_pos.le r) x
      intro v w
      simpa [S,projIcc_of_mem A.T_pos.le t.property] using (strain_symmetric_of_frame_wronskian F G H B S J A.T A.T_pos (fun r hr ↦ show HasDerivWithinAt F (G r) (Icc 0 A.T) r by
          simpa [F,G,SmoothTimeField.realField,extendPath,
            projIcc_of_mem A.T_pos.le hr] using A.frame_time ⟨r,hr⟩ x) (fun r hr ↦ show HasDerivWithinAt G (H r) (Icc 0 A.T) r by
          simpa [G,H,SmoothTimeField.realField,extendPath,
            projIcc_of_mem A.T_pos.le hr] using A.first_time ⟨r,hr⟩ x)
          (fun r _ v => A.second_equation (projIcc 0 A.T A.T_pos.le r) x v)
          (fun r _ => E.curvature_symmetric (projIcc 0 A.T A.T_pos.le r) x)
          (fun r _ v => A.strain_equation (projIcc 0 A.T A.T_pos.le r) x v)
          (fun r _ v => A.inverse_right (projIcc 0 A.T A.T_pos.le r) x v)
          (by
            intro v w
            simpa [S,Parent.zeroTime,projIcc_of_mem A.T_pos.le (show (0 : ℝ) ∈ Icc 0 A.T from
              ⟨le_rfl,A.T_pos.le⟩)] using hzero v w) t t.property) v w) (A.ell⁻¹ • a) (show (A.strain.field A.zeroTime (A.ell⁻¹ • a)).IsSymmetric by
          rw [E.strain_eq,hA,A.position_initial]
          apply (curlMatrix_eq_zero_iff_isSymmetric _).1
          rw [← vectorCurl_eq_matrix _ a ((E.velocity_smooth A.zeroTime).differentiable (by simp) a)]
          exact hzero)
  rw [E.strain_eq,hA] at hB
  rw [vectorCurl_eq_matrix _ _ ((E.velocity_smooth t).differentiable (by simp) _)]
  exact (curlMatrix_eq_zero_iff_isSymmetric _).2 hB

end EulerParentPacketFrames.Evolution
