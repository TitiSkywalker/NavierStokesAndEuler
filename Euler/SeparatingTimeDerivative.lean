module

public import Euler.ContinuousTimeIntegral
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! A continuous Banach-valued path has its strong time derivative once
that derivative is continuous and is verified through a separating family
of bounded linear observations. The proof reconstructs the actual Bochner
primitive and does not infer strong convergence from pointwise convergence. -/

noncomputable section

namespace EulerSeparatingTimeDerivative

open Set MeasureTheory EulerVolterraConvolution EulerContinuousTimeIntegral
open scoped Topology

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T,E))
  (L : I → E →L[ℝ] F)
  (hsep : Function.Injective (fun u => fun i => L i u))
  (hd : ∀ i t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r => L i (extendPath T hT f r)) (L i (g ⟨t,ht.1.le,ht.2.le⟩)) t)

include hsep hd in
theorem eq_initial_add_integral t :
    f t = f ⟨0,le_rfl,hT⟩ + integral T hT g t := by
  apply hsep
  funext i
  change L i (f t) = L i (f ⟨0,le_rfl,hT⟩ + integral T hT g t)
  have hc : Continuous (fun r => L i (extendPath T hT f r)) :=
    (L i).continuous.comp (extendPath_continuous T hT f)
  rw [map_add,(show L i (integral T hT g t) = L i (f t)-L i (f ⟨0,le_rfl,hT⟩) by
      rw [integral_apply, realIntegral,
        ← (L i).intervalIntegral_comp_comm ((extendPath_continuous T hT g).intervalIntegrable 0 t)]
      simpa [extendPath,projIcc_of_mem hT t.property,
        projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
            hc.continuousOn (f' := fun r => L i (extendPath T hT g r))
            (fun r hr => by
              have hrT : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_le t.property.2⟩
              simpa [extendPath,projIcc_of_mem hT ⟨hrT.1.le,hrT.2.le⟩]
                using hd i r hrT)
            (((L i).continuous.comp (extendPath_continuous T hT g) : Continuous (fun r => L i (extendPath T hT g r))).intervalIntegrable 0 t)))]
  abel

include hsep hd in
theorem hasDerivWithinAt t :
    HasDerivWithinAt (extendPath T hT f) (g t) (Icc (0 : ℝ) T) t := by
  apply (show HasDerivWithinAt
      (f ⟨0,le_rfl,hT⟩+realIntegral T hT g ·) (g t) (Icc (0 : ℝ) T) t by
      have hp := (realIntegral_hasDerivAt T hT g t).const_add (f ⟨0,le_rfl,hT⟩)
      rw [show extendPath T hT g t = g t from by
        simp [extendPath,projIcc_of_mem hT t.property]] at hp
      exact hp.hasDerivWithinAt).congr_of_mem _ t.property
  intro r hr
  simpa [extendPath,projIcc_of_mem hT hr,integral_apply] using
    eq_initial_add_integral T hT f g L hsep hd ⟨r,hr⟩

end EulerSeparatingTimeDerivative
