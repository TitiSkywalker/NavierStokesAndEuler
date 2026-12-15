module
public import Euler.LpSupportedMultiplier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Defs
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
public import Euler.LpTranslation
import Euler.CylinderSobolevSpace
import Mathlib.Order.Grade
import Euler.ClosedTranslationGraph
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# Actual spatial translations between supported L² spaces

Translation is the genuine measure-preserving action on ordinary R³ L².
A compact support inside an open set has a translation neighborhood in
which the translated data lie in one fixed larger supported space. This
margin is qualitative and does not occur in any operator-norm constant.
-/

noncomputable section


namespace EulerLpSupportedTranslation

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpSupportedSubspace
  EulerLpSupportedMultiplier EulerLpTranslation
open scoped BoundedContinuousFunction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exact support set of a translated field. -/
def shiftedSet (a : Space) (S : Set Space) : Set Space := {x | x+a ∈ S}

/-- Translation carries an actual supported L² field into its translated support set. -/
theorem translation_mem (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) (u : supportedSpace (V := V) volume S hS) :
    translation a (u : L2Space V) ∈ supportedSpace volume Ω hΩ := by
  apply (mem_supportedSpace_ae volume Ω hΩ _).2
  have hu := (mem_supportedSpace_ae volume S hS (u : L2Space V)).1 u.property
  filter_upwards [translation_ae a (u : L2Space V),
    (measurePreserving_add_right (volume : Measure Space) a).quasiMeasurePreserving.ae hu]
    with x hx hout hnot
  rw [hx]
  apply hout
  intro hs
  exact hnot (hsub hs)

/-- Actual isometric translation into a fixed larger supported space. -/
def intoLarger (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) :
    supportedSpace (V := V) volume S hS →ₗᵢ[ℝ] supportedSpace (V := V) volume Ω hΩ where
  toLinearMap := ((translation (V := V) a).toLinearMap.comp (supportedSpace volume S hS).subtype).codRestrict
    (supportedSpace volume Ω hΩ) (translation_mem a S Ω hS hΩ hsub)
  norm_map' := fun u => (translation a).norm_map (u : L2Space V)

@[simp] theorem intoLarger_coe (a : Space) (S Ω : Set Space) (hS : MeasurableSet S) (hΩ : MeasurableSet Ω)
    (hsub : shiftedSet a S ⊆ Ω) (u : supportedSpace (V := V) volume S hS) :
    (intoLarger a S Ω hS hΩ hsub u : L2Space V) = translation a (u : L2Space V) := rfl

/-- Compactly supported data have a qualitative translation neighborhood
inside any prescribed larger open support region. -/
theorem compact_support_translation_margin (K Ω : Set Space) (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hsub : K ⊆ Ω) : ∃ δ : ℝ, 0 < δ ∧ ∀ a : Space, ‖a‖ < δ → shiftedSet a K ⊆ Ω := by
  obtain ⟨δ,hδ,hinside⟩ := hK.exists_thickening_subset_open hΩ hsub
  refine ⟨δ,hδ,?_⟩
  intro a ha x hx
  apply hinside
  apply Metric.mem_thickening_iff.2
  refine ⟨x+a,hx,?_⟩
  simpa [sub_add_eq_sub_sub] using ha

end EulerLpSupportedTranslation
