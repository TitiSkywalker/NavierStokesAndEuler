module

public import NavierStokes.R3.ProblemStatement
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-!
# Compact support under spatial rescaling

A nonzero spatial dilation leaves time unchanged, so it preserves compact
support contained in positive time. The same inverse image of a compact spatial
set contains the supports of all rescaled time slices.
-/

noncomputable section

open Set

namespace NavierStokesR3.ProblemStatement

/-- A continuous spatial dilation maps compact sets to compact sets. -/
theorem isCompact_spatialScale_image {K : Set Space} (hK : IsCompact K) (b : ℝ) :
    IsCompact ((fun x => b⁻¹ • x) '' K) :=
  hK.image (continuous_id.const_smul b⁻¹)

/-- A fixed inverse dilation contains the support of a rescaled spatial slice,
with no assumption on the amplitude. -/
theorem tsupport_spatialScale_subset {V} [Zero V] [SMulZeroClass ℝ V]
    {f : Space → V} {K} (hf : tsupport f ⊆ K)
    (a b : ℝ) (hb : b ≠ 0) :
    tsupport (fun x => a • f (b • x)) ⊆
      (fun x => b⁻¹ • x) '' K := by
  intro x hx
  exact ⟨b • x, hf (tsupport_comp_subset_preimage f (continuous_id.const_smul b)
      (tsupport_smul_subset_right (fun _ => a) (fun x => f (b • x)) hx) : b • x ∈ tsupport f), by simp [smul_smul, hb]⟩

/-- Spatial scaling and amplitude scaling preserve compact force support in
strictly positive time. -/
theorem CompactPositiveTimeSupport.spatialScale {f}
    (hf : CompactPositiveTimeSupport f) (a b : ℝ) (hb : b ≠ 0) :
    CompactPositiveTimeSupport (fun z : SpaceTime => a • f (z.1, b • z.2)) := by
  have hA : tsupport (fun z => a • f (z.1, b • z.2)) ⊆
      (fun z => (z.1, b⁻¹ • z.2)) '' tsupport f := by
    intro z hz
    exact ⟨(z.1, b • z.2), (tsupport_comp_subset_preimage f
        (continuous_fst.prodMk (continuous_snd.const_smul b))
        (tsupport_smul_subset_right (fun _ : SpaceTime => a)
          (fun z => f (z.1, b • z.2)) hz) : (z.1, b • z.2) ∈ tsupport f), by simp [hb]⟩
  constructor
  · exact ((fun {K : Set SpaceTime}
   hK ↦ (hK.image (continuous_fst.prodMk (continuous_snd.const_smul b⁻¹)) : IsCompact ((fun z => (z.1, b⁻¹ • z.2)) '' K))) hf.1).of_isClosed_subset
      (isClosed_tsupport _) hA
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hA hz
    exact ⟨(hf.2 hw).1, mem_univ _⟩

end NavierStokesR3.ProblemStatement
