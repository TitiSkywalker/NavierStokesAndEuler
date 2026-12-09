module

public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
An explicit extension converts one-sided derivatives on a nondegenerate
closed time interval into ordinary derivatives there.  It uses affine tails
whose slopes are the actual endpoint derivatives.
-/

noncomputable section


namespace EulerClosedIntervalDerivativeExtension

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineExtension (f : ℝ → E) (g₀ gT : E) (T t : ℝ) : E :=
  if t < 0 then f 0 + t • g₀ else if T < t then f T + (t-T) • gT else f t

theorem affineExtension_eq {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (ht : t ∈ Icc 0 T) : affineExtension f g₀ gT T t = f t := by
  simp only [affineExtension, not_lt.2 ht.1, not_lt.2 ht.2, ite_false]

theorem exists_extension {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) :
    ∃ F : ℝ → E, EqOn F f (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt F (g t) t := by
  refine ⟨affineExtension f (g 0) (g T) T, fun _ ht => affineExtension_eq ht, ?_⟩
  intro t ht
  exact (fun {f g : ℝ → E} {T t : ℝ}
      (hT : 0 < T) (ht : t ∈ Icc 0 T)
      (hf : HasDerivWithinAt f (g t) (Icc 0 T) t) ↦ show HasDerivAt (affineExtension f (g 0) (g T) T) (g t) t by
      have hwithin : HasDerivWithinAt (affineExtension f (g 0) (g T) T) (g t) (Icc 0 T) t :=
        hf.congr_of_mem (fun _ hs => affineExtension_eq hs) ht
      by_cases ht0 : t = 0
      · subst t
        simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using ((show HasDerivAt (fun s : ℝ => f 0+s • g 0) (g 0) 0 by simpa only [one_smul, id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (g 0)).const_add (f 0)).hasDerivWithinAt.congr_of_mem
            (fun s (hs : s ∈ Iic (0:ℝ)) => (fun {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
            (hT : 0 ≤ T) (ht : t ≤ 0) ↦ show affineExtension f g₀ gT T t = f 0+t • g₀ by
                rcases ht.eq_or_lt with rfl | ht
                · simp [affineExtension, not_lt.2 hT]
                · simp only [affineExtension, ht, ite_true]) (gT := g T) hT.le hs) self_mem_Iic).union (hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT))
      · by_cases htT : t = T
        · subst t
          have hr := (show HasDerivAt (fun s : ℝ => f T+(s-T) • g T) (g T) T by simpa only [one_smul, id_eq] using (((hasDerivAt_id T).sub_const T).smul_const (g T)).const_add (f T)).hasDerivWithinAt.congr_of_mem
            (fun s (hs : s ∈ Ici T) => (fun {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
          (hT : 0 ≤ T) (ht : T ≤ t) ↦ show affineExtension f g₀ gT T t = f T+(t-T) • gT by
                rcases ht.eq_or_lt with rfl | ht
                · simp [affineExtension, not_lt.2 hT]
                · simp only [affineExtension, not_lt.2 (hT.trans ht.le), ht, ite_false, ite_true]) (g₀ := g 0) hT.le hs) self_mem_Ici
          simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)).union hr
        · exact hwithin.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0))
            (lt_of_le_of_ne ht.2 htT))) hT ht (hf t ht)

end EulerClosedIntervalDerivativeExtension
