module

public import NavierStokes.R3.ProblemStatement
public import Aesop.BuiltinRules
public import Aesop.Main
public import Init.BinderPredicates
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.ContDiff.Basic
open Metric

@[expose] public section

/-!
# Time derivatives of integrals with uniform compact spatial support

The public statements use the ordinary volume integral over all of R³.
Uniform compact support supplies integrability and a local dominating function.
-/


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace NavierStokesR3.CompactTimeIntegral
open scoped Topology ContDiff

open ProblemStatement

variable {E : Type*} [NormedAddCommGroup E]

/-- Joint continuity on a time set gives continuity of each spatial slice. -/
theorem continuous_slice {F : ℝ × Space → E} {s}
    (hF : ContinuousOn F (s ×ˢ univ)) {t} (ht : t ∈ s) :
    Continuous (fun x => F (t, x)) := hF.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, mem_univ _⟩)

variable [NormedSpace ℝ E]

/-- Ordinary spatial integration preserves continuity on the time set under
uniform compact support. In particular the time set may be a closed interval. -/
theorem continuousOn_integral {F : ℝ × Space → E} {s} {K}
    (hK : IsCompact K) (hF : ContinuousOn F (s ×ˢ univ))
    (hsupp : ∀ t ∈ s, ∀ x ∉ K, F (t, x) = 0) :
    ContinuousOn (fun t => ∫ x, F (t, x)) s := continuousOn_integral_of_compact_support hK hF
    (fun t x ht hx => hsupp t ht x hx)

/-- A time derivative vanishes outside the uniform spatial support at every
interior time. -/
theorem derivative_eq_zero_outside {F G : ℝ × Space → E} {a b} {K : Set Space}
    (hsupp : ∀ t ∈ Ioo a b, ∀ x ∉ K, F (t, x) = 0)
    (hderiv : ∀ t ∈ Ioo a b, ∀ x,
      HasDerivAt (fun r => F (r, x)) (G (t, x)) t)
    {t} (ht : t ∈ Ioo a b) {x} (hx : x ∉ K) :
    G (t, x) = 0 := by
  apply (hderiv t ht x).unique
  apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact hsupp r hr x hx

/-- The time derivative of a jointly C¹ field at an interior time is the
full derivative evaluated on the time direction. -/
theorem hasDerivAt_time_of_contDiffOn {F : ℝ × Space → E} {a b t}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (ht : t ∈ Ioo a b) x :
    HasDerivAt (fun r => F (r, x)) (fderiv ℝ F (t, x) (1, 0)) t := by
  have hA : (t, x) ∈ Ioo a b ×ˢ (univ : Set Space) := ⟨ht, mem_univ _⟩
  simpa [Function.comp_def, id_eq] using (((hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)) : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ)).differentiableOn (by norm_num) _ hA).differentiableAt ((isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo a b ×ˢ (univ : Set Space))).mem_nhds hA) : DifferentiableAt ℝ F (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The time component of the full derivative is jointly continuous in the
interior of the time slab. -/
theorem continuousOn_timeFDeriv_of_contDiffOn {F : ℝ × Space → E} {a b}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p => fderiv ℝ F p (1, 0))
      (Ioo a b ×ˢ univ) := ((hF.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)) : ContDiffOn ℝ 1 F (Ioo a b ×ˢ univ)).continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ : IsOpen (Ioo a b ×ˢ (univ : Set Space))) (by norm_num)).clm_apply continuousOn_const

/-- The ordinary one-dimensional time derivative of a jointly C¹ field is
jointly continuous at interior times. -/
theorem continuousOn_timeDeriv_of_contDiffOn {F : ℝ × Space → E} {a b}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p => deriv (fun r => F (r, p.2)) p.1)
      (Ioo a b ×ˢ univ) := by
  apply (continuousOn_timeFDeriv_of_contDiffOn hF).congr
  intro p hp
  exact (hasDerivAt_time_of_contDiffOn hF hp.1 p.2).deriv

/-- A convenient form of differentiation under the spatial integral in which
the derivative is supplied pointwise only at the time being considered. -/
theorem hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    {F} {G : Space → E} {a b t : ℝ} {K}
    (hK : IsCompact K) (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ))
    (hsupp : ∀ r ∈ Icc a b, ∀ x ∉ K, F (r, x) = 0)
    (ht : t ∈ Ioo a b)
    (hderiv : ∀ x, HasDerivAt (fun r => F (r, x)) (G x) t) :
    HasDerivAt (fun r => ∫ x, F (r, x)) (∫ x, G x) t := by
  have h : HasDerivAt (fun r => ∫ x, F (r, x))
      (∫ x, deriv (fun r => F (r, x)) t) t := by
    apply (fun {F G : ℝ × Space → E} {a b t : ℝ} {K : Set Space}
        (hK : IsCompact K) (hF : ContinuousOn F (Ioo a b ×ˢ univ))
        (hG : ContinuousOn G (Ioo a b ×ˢ univ))
        (hsupp : ∀ r ∈ Ioo a b, ∀ x ∉ K, F (r, x) = 0)
        (hderiv : ∀ r ∈ Ioo a b, ∀ x : Space,
          HasDerivAt (fun q => F (q, x)) (G (r, x)) r)
        (ht : t ∈ Ioo a b) ↦ show HasDerivAt (fun r => ∫ x, F (r, x))
          (∫ x, G (t, x)) t by
        obtain ⟨ε, hε, hD⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds ht.1 ht.2)
        have hB : closedBall t (ε / 2) ⊆ Ioo a b :=
          (closedBall_subset_ball (half_lt_self hε)).trans hD
        obtain ⟨C, hC⟩ := ((isCompact_closedBall t (ε / 2)).prod hK).exists_bound_of_continuousOn
          (hG.mono (Set.prod_mono hB (subset_univ K)))
        have hA := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun r x => F (r, x)) (F' := fun r x => G (r, x))
          (μ := volume.restrict K) (bound := fun _ => C) (ball_mem_nhds t (half_pos hε : 0 < ε / 2))
          (by
            filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
            exact (continuous_slice hF hr).aestronglyMeasurable)
          ((continuous_slice hF ht).continuousOn.integrableOn_compact hK)
          ((continuous_slice hG ht).aestronglyMeasurable)
          (show ∀ᵐ x ∂(volume.restrict K),
            ∀ r ∈ ball t (ε / 2), ‖G (r, x)‖ ≤ C by
              filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
              intro r hr
              exact hC (r, x) ⟨ball_subset_closedBall hr, hx⟩) (integrableOn_const (C := C) hK.measure_ne_top)
          (Eventually.of_forall (fun x r hr => hderiv r ((ball_subset_closedBall.trans hB : ball t (ε / 2) ⊆ Ioo a b) hr) x))).2
        rw [(setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx => derivative_eq_zero_outside hsupp hderiv ht hx) : (∫ x in K, G (t, x)) = ∫ x, G (t, x))] at hA
        apply hA.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hsupp r hr x hx)).symm) hK
      (hF.continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)))
      (continuousOn_timeDeriv_of_contDiffOn hF)
      (fun r hr x hx => hsupp r (Ioo_subset_Icc_self hr) x hx) _ ht
    intro r hr x
    exact (hasDerivAt_time_of_contDiffOn hF hr x).differentiableAt.hasDerivAt
  rwa [(integral_congr_ae (Eventually.of_forall (fun x => (hderiv x).deriv)) : (∫ x, deriv (fun r => F (r, x)) t) = ∫ x, G x)] at h

end NavierStokesR3.CompactTimeIntegral
