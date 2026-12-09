module

public import Euler.CorrectionDifferencePDE
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! The literal difference equation of two actual inviscid corrections. -/

noncomputable section

namespace EulerInviscidDifferencePDE

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCorrectionOperators
  EulerCorrectionDifferencePDE EulerVolterraConvolution

variable (period : ℝ) [Fact (0 < period)]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- Subtracting the actual inviscid correction equations gives the zero-viscosity difference equation. -/
theorem inviscid_difference_hasDerivAt {q} hq T hT
    (D : CorrectionData period q (Icc (0 : ℝ) T))
    (u v : C(Icc (0 : ℝ) T,SobolevSpace period (q+1)))
    (hu : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT u r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩))) t)
    (hv : ∀ t (ht : t ∈ Ioo 0 T),
      HasDerivAt (fun r => value period (extendPath T hT v r))
        (value period ((D.coefficients period hq).apply ⟨t,ht.1.le,ht.2.le⟩ (v ⟨t,ht.1.le,ht.2.le⟩))) t)
    t (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT u r)-value period (extendPath T hT v r))
      (differenceRhs period D hq 0 0 ⟨t,ht.1.le,ht.2.le⟩ (u ⟨t,ht.1.le,ht.2.le⟩) (v ⟨t,ht.1.le,ht.2.le⟩)) t := by
  have hd := (hu t ht).sub (hv t ht)
  rw [D.source_value period hq,D.source_value period hq] at hd
  apply hd.congr_deriv
  simpa [zero_smul,zero_sub] using (differenceRhs_eq_sub period D hq 0 0 ⟨t,ht.1.le,ht.2.le⟩
      (u ⟨t,ht.1.le,ht.2.le⟩) (v ⟨t,ht.1.le,ht.2.le⟩)).symm

end EulerInviscidDifferencePDE
