module

public import Euler.MeanHarmonicScaling
public import Euler.MeanScalarMollification
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open Filter

@[expose] public section

/-! A fixed shrinking compact mollifier and distributional scalar harmonicity. -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian EulerSmoothLimit EulerNoncompactTransport
open scoped ContDiff Convolution Topology

/-- Harmonicity tested against genuine smooth compactly supported scalar functions. -/
def ScalarWeakHarmonicOn (U : Set Space) (f : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
    (∫ x, f x * Δ φ x) = 0

def interiorMollifier (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := (1/16 : ℝ) * cutoffScale n
  rOut := (1/8 : ℝ) * cutoffScale n
  rIn_pos := mul_pos (by norm_num) (cutoffScale_pos n)
  rIn_lt_rOut := by
    have hc := cutoffScale_pos n
    nlinarith

theorem interiorMollifier_rOut_le n : (interiorMollifier n).rOut ≤ 1/4 := by
  change (1/8 : ℝ) * cutoffScale n ≤ 1/4
  have hc := cutoffScale_le_one n
  linarith

/-- A uniform squared pointwise bound passes from these genuine mollifiers to f. -/
theorem ae_bound_of_scalarMollification_bound f (hf : MemLp f 2 volume)
    (U : Set Space) C
    (hbound : ∀ n x, x ∈ U → scalarMollification (interiorMollifier n) f x ^ 2 ≤ C) :
    ∀ᵐ x ∂volume, x ∈ U → f x ^ 2 ≤ C := by
  filter_upwards [(ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (show Tendsto (fun n => (interiorMollifier n).rOut) atTop (𝓝 (0 : ℝ)) by simpa [interiorMollifier, mul_zero] using cutoffScale_tendsto.const_mul (1/8 : ℝ)) (Eventually.of_forall (fun n ↦ show (interiorMollifier n).rOut ≤ 2 * (interiorMollifier n).rIn by
          change (1/8 : ℝ) * cutoffScale n ≤ 2 * ((1/16 : ℝ) * cutoffScale n)
          ring_nf
          exact le_rfl))
      (hf.locallyIntegrable (by norm_num)) : ∀ᵐ x ∂volume, Tendsto (fun n => scalarMollification (interiorMollifier n) f x)
   atTop (𝓝 (f x)))] with x hx
  intro hxU
  exact le_of_tendsto (hx.pow 2) (Eventually.of_forall fun n => hbound n x hxU)

end EulerMeanHarmonic
