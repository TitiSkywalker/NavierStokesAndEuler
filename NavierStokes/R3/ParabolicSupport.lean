module

public import NavierStokes.R3.SpatialSupportScaling
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Result

@[expose] public section

/-!
# Support after affine time and spatial rescaling

Positive affine time slopes and nonpositive time offsets preserve the force
class. A sufficiently large spatial dilation puts any compact spatial support
inside the central coordinate cube.
-/

noncomputable section

open Set

namespace NavierStokesR3.ProblemStatement

/-- Affine pullback with a positive time slope and a nonpositive offset
preserves compact support in strictly positive time. -/
theorem CompactPositiveTimeSupport.affineScale {f}
    (hf : CompactPositiveTimeSupport f) (a b c d : ℝ) (hb : b ≠ 0)
    (hc : 0 < c) (hd : d ≤ 0) :
    CompactPositiveTimeSupport
      (fun z : SpaceTime => a • f (c * z.1 + d, b • z.2)) := by
  have hA : tsupport (fun z => a • f (c * z.1 + d, b • z.2)) ⊆
      (fun z => ((z.1 - d) / c, b⁻¹ • z.2)) '' tsupport f := by
    intro z hz
    refine ⟨(c * z.1 + d, b • z.2), (tsupport_comp_subset_preimage f
        (((continuous_fst.const_mul c).add continuous_const).prodMk
          (continuous_snd.const_smul b))
        (tsupport_smul_subset_right (fun _ : SpaceTime => a)
          (fun z => f (c * z.1 + d, b • z.2)) hz) : (c * z.1 + d, b • z.2) ∈ tsupport f), ?_⟩
    apply Prod.ext
    · grind
    · simp [hb]
  constructor
  · exact ((fun {K : Set SpaceTime} hK ↦ show IsCompact ((fun z => ((z.1 - d) / c, b⁻¹ • z.2)) '' K) by
      refine IsCompact.image hK ?_
      · fun_prop) hf.1).of_isClosed_subset
      (isClosed_tsupport _) hA
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hA hz
    refine ⟨div_pos (sub_pos.2 ?_) hc, mem_univ _⟩
    exact hd.trans_lt (hf.2 hw).1

/-- Every compact spatial set can be put in the central quarter cube by an
inverse dilation whose factor is greater than one. -/
theorem exists_spatialScale_into_quarterCube {K} (hK : IsCompact K) :
    ∃ b : ℝ, 1 < b ∧ ∀ x ∈ (fun y : Space => b⁻¹ • y) '' K,
      ∀ i, |x i| ≤ (1 / 4 : ℝ) := by
  obtain ⟨R, hR, hA⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨4 * R + 2, by linarith, ?_⟩
  rintro x ⟨y, hy, rfl⟩ i
  have hb : 0 < 4 * R + 2 := by linarith
  have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans (hA y hy)
  change |(4 * R + 2)⁻¹ * y i| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.2 hb)]
  simpa [div_eq_mul_inv, mul_comm] using (show |y i| / (4 * R + 2) ≤ (1 / 4 : ℝ) by
      apply (div_le_iff₀ hb).2
      linarith)

end NavierStokesR3.ProblemStatement
