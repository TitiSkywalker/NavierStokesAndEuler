module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Support

@[expose] public section

/-!
# A uniform spatial square-integral bound for compactly supported forces

Compact spacetime support gives one compact spatial set supporting all slices.
Continuity of the parameterized integral then supplies a finite bound on the
closed time interval `[0, 1]`.
-/


noncomputable section

open Set MeasureTheory

namespace NavierStokesR3.CompactForceBound

open NavierStokes.ProblemStatement

/-- A continuous force of compact spacetime support has uniformly bounded
spatial square integrals on the unit time interval. -/
theorem exists_uniform_l2sq_bound {f : VelocityField}
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun x => ‖f (t, x)‖ ^ 2) volume ∧
        (∫ x, ‖f (t, x)‖ ^ 2 ∂volume) ≤ C := by
  let K : Set Space := Prod.snd '' tsupport f
  have hK : IsCompact K := hcf.isCompact.image continuous_snd
  have hA (t : ℝ) (x : Space) (hx : x ∉ K) : f (t, x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hx ⟨(t, x), hz, rfl⟩
  obtain ⟨C, hC, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn (show ContinuousOn (fun t => ∫ x, ‖f (t, x)‖ ^ 2 ∂volume)
        (Icc (0 : ℝ) 1) by
        apply continuousOn_integral_of_compact_support hK
        · exact (hf.norm.pow 2).continuousOn
        · intro t x _ hx
          simp [hA t x hx, norm_zero, zero_pow (by decide : 2 ≠ 0)])).isBounded.exists_pos_norm_le
  refine ⟨C, hC.le, ?_⟩
  intro t ht
  refine ⟨(fun t ↦ show Integrable (fun x => ‖f (t, x)‖ ^ 2) volume by
      exact ((hf.comp (continuous_const.prodMk continuous_id) : Continuous (fun x => f (t, x))).norm.pow 2).integrable_of_hasCompactSupport ((fun t ↦ show HasCompactSupport (fun x => ‖f (t, x)‖ ^ 2) by
          apply HasCompactSupport.intro hK
          intro x hx
          simp [hA t x hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]) t)) t, ?_⟩
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hB _ ⟨t, ht, rfl⟩))

end NavierStokesR3.CompactForceBound
