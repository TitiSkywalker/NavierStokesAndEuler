module

public import NavierStokes.Flatness
public import NavierStokes.ChartScales
public import NavierStokes.ParametricTorusInverse
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import NavierStokes.SmoothFourierData
public import NavierStokes.RadialAlias
open intervalIntegral

@[expose] public section

/-!
# Exact radial aliases and Fourier suppression

The compactification defect is retained as an actual function. Its averaging
and integration-by-parts identities concern genuine Bochner integrals.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace NavierStokes.FourierAlias
open scoped ContDiff Interval Topology BigOperators

open TorusInverse

abbrev State := ℝ × Plane

section Averages

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integer translation invariance of an actual function on the universal cover. -/
noncomputable def TorusPeriodic (f : Plane → F) : Prop :=
  ∀ Y, ∀ k : Frequency, f (Y + ((k.1 : ℝ), (k.2 : ℝ))) = f Y

/-- The actual normalized unit-square average. -/
noncomputable def torusMean (f : Plane → F) : F :=
  ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x, y)

noncomputable def sliceMean (f : State → F) (U : ℝ) : F := torusMean (fun Y => f (U, Y))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem torusPeriodic_first {f : Plane → F} (hp : TorusPeriodic f) y :
    Periodic (fun x => f (x, y)) 1 := by
  intro x
  simpa using hp (x, y) (1, 0)

theorem periodic_integral_translate {g : ℝ → F} (hg : Periodic g 1) c :
    (∫ x in (0 : ℝ)..1, g (x + c)) = ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_comp_add_right]
  simpa [zero_add, add_zero, add_comm] using hg.intervalIntegral_add_eq c 0

/-- Averaging is invariant under any real torus translation. -/
theorem torusMean_translate {f : Plane → F} (hp : TorusPeriodic f) Y :
    torusMean (fun Z => f (Z + Y)) = torusMean f := by
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) = _
  simp_rw [(fun y ↦ (periodic_integral_translate (torusPeriodic_first hp (y + Y.2)) Y.1 : (∫ x in (0 : ℝ)..1, f (x + Y.1, y + Y.2)) =
      ∫ x in (0 : ℝ)..1, f (x, y + Y.2)))]
  exact periodic_integral_translate (show Periodic (fun y => ∫ x in (0 : ℝ)..1, f (x, y)) 1 by
      intro y
      apply integral_congr
      intro x _
      exact (fun {f : Plane → F} hp x ↦ show Periodic (fun y => f (x, y)) 1 by
          intro y
          simpa using hp (x, y) (0, 1)) hp x y) Y.2

theorem torusMean_smul (c : ℝ) (f : Plane → F) :
    torusMean (c • f ·) = c • torusMean f := by simp [torusMean, intervalIntegral.integral_smul]

/-- Fubini on two compact real intervals. -/
theorem intervalIntegral_comm {g : Plane → F} (hg : Continuous g)
    {a b c d} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ y in c..d, ∫ x in a..b, g (x, y)) = ∫ x in a..b, ∫ y in c..d, g (x, y) := by
  simp [integral_of_le hab, integral_of_le hcd]
  apply (integral_integral_swap ?_).symm
  change Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem continuous_parameter_interval {H : Type} [TopologicalSpace H]
    [FirstCountableTopology H] [LocallyCompactSpace H] {g : H × ℝ → F}
    (hg : Continuous g) {a b} (hab : a ≤ b) :
    Continuous (fun x => ∫ u in a..b, g (x, u)) := by
  rw [(show (fun x => ∫ u in a..b, g (x, u)) =
      (fun x => ∫ u in Icc a b, g (x, u)) by
      funext x
      rw [integral_of_le hab, integral_Icc_eq_integral_Ioc])]
  exact continuous_parametric_integral_of_continuous (f := fun x u => g (x, u)) hg isCompact_Icc

theorem torusMean_add {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y => f Y + g Y) = torusMean f + torusMean g := by
  unfold torusMean
  simp_rw [(fun y ↦ (intervalIntegral.integral_add
      ((hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _) : (∫ x in (0 : ℝ)..1, f (x, y) + g (x, y)) =
      (∫ x in (0 : ℝ)..1, f (x, y)) + ∫ x in (0 : ℝ)..1, g (x, y)))]
  exact intervalIntegral.integral_add ((continuous_parameter_interval (g := fun p => f (p.2, p.1))
      (hf.comp (continuous_snd.prodMk continuous_fst)) (by norm_num) : Continuous (fun y => ∫ x in (0 : ℝ)..1, f (x, y))).intervalIntegrable _ _) ((continuous_parameter_interval (g := fun p => g (p.2, p.1))
      (hg.comp (continuous_snd.prodMk continuous_fst)) (by norm_num) : Continuous (fun y => ∫ x in (0 : ℝ)..1, g (x, y))).intervalIntegrable _ _)

theorem torusMean_sub {f g : Plane → F} (hf : Continuous f) (hg : Continuous g) :
    torusMean (fun Y => f Y - g Y) = torusMean f - torusMean g := by
  simp [sub_eq_add_neg]
  rw [torusMean_add hf hg.fun_neg, (fun (f : Plane → F) ↦ show torusMean (-f ·) = -torusMean f by simp [torusMean, intervalIntegral.integral_neg])]

/-- The torus and radial averages commute as actual iterated integrals. -/
theorem torusMean_intervalIntegral {g : State → F} (hg : Continuous g)
    {a b} (hab : a ≤ b) :
    torusMean (fun Y => ∫ s in a..b, g (s, Y)) = ∫ s in a..b, sliceMean g s := by
  change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) = _
  simp_rw [(fun y ↦ show (∫ x in (0 : ℝ)..1, ∫ s in a..b, g (s, (x, y))) =
      ∫ s in a..b, ∫ x in (0 : ℝ)..1, g (s, (x, y)) by
      exact intervalIntegral_comm (g := fun p => g (p.1, (p.2, y)))
        (hg.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) hab (by norm_num))]
  exact intervalIntegral_comm (show Continuous (fun p => ∫ x in (0 : ℝ)..1, g (p.1, (x, p.2))) by
      exact continuous_parameter_interval (g := fun p : Plane × ℝ => g (p.1.1, (p.2, p.1.2)))
        (hg.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
        (by norm_num : (0 : ℝ) ≤ 1)) hab (by norm_num)

variable [CompleteSpace F]

end Averages

section IntegrationByParts

end IntegrationByParts

section ActualFourierInverse

open ParametricTorusInverse

end ActualFourierInverse

section SmallScale

end SmallScale

end NavierStokes.FourierAlias
