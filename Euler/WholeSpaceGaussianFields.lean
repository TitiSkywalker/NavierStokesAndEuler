module

public import Euler.WholeSpaceGaussianEvolution
public import Euler.WholeSpaceGaussianLow
public import Euler.OrdinaryH3Norms
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Euler.MeanHarmonicDerivatives
public import Euler.MeanSobolevBoundedField

@[expose] public section

/-! The heat estimates specialized to genuine ordinary smooth L² fields. -/

noncomputable section

namespace EulerWholeSpaceGaussian

open MeasureTheory InnerProductSpace EulerSmoothLimit Filter Set ContinuousLinearMap
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSobolevBoundedField
  EulerOrdinarySobolev EulerVectorCalculus EulerMeanHarmonic Laplacian
open scoped ContDiff ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_integrable_of_memLp {t} (ht : 0 < t)
    (f : Space → V) (hf : MemLp f 2 volume) x :
    Integrable (fun y => kernel t y • f (x+y)) := memLp_one_iff_integrable.1 ((hf.comp_measurePreserving (measurePreserving_add_left (volume : Measure Space) x) : MemLp (fun y => f (x+y)) 2 volume).smul (kernel_memLp ht))

theorem average_sub {t} (ht : 0 < t) (f g : Space → V)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) x :
    average t (fun y => f y-g y) x = average t f x-average t g x := by simp_all [average, smul_sub, integral_sub, average_integrable_of_memLp]

theorem average_sum {t} (ht : 0 < t) (f : Fin 3 → Space → V)
    (hf : ∀ i, MemLp (f i) 2 volume) x :
    average t (∑ i : Fin 3, f i ·) x = ∑ i, average t (f i) x := by simp_all [average, Finset.smul_sum, integral_finsetSum, average_integrable_of_memLp]

theorem secondAverage_directional_bound {t} (ht : 0 < t)
    (A : SmoothL2Field V) j x :
    ‖secondAverage t (A.directionalField (axis j)).field x‖ ≤
      3*t^(-(3:ℝ)/4)*‖A.jetLp 3‖ := by
  let w (i : Fin 3) : Fin 3 → Fin 3 := ![i,i,j]
  have h (i : Fin 3) : ‖average t (wordField A (w i)).field x‖ ≤
      t^(-(3:ℝ)/4)*‖A.jetLp 3‖ :=
    (average_smoothField_norm ht (wordField A (w i)) x).trans
      (mul_le_mul_of_nonneg_left (wordField_toLp_norm_le A (w i)) (Real.rpow_nonneg ht.le _))
  unfold secondAverage
  calc
    _ ≤ ∑ i, ‖average t (wordField A (w i)).field x‖ := by
      simpa [(fun i ↦ show (wordField A (w i)).field =
      fun z => fderiv ℝ (fun y => fderiv ℝ (A.directionalField (axis j)).field y
        (EuclideanSpace.single i 1)) z (EuclideanSpace.single i 1) by rfl)] using norm_sum_le Finset.univ (fun i => average t (wordField A (w i)).field x)
    _ ≤ ∑ _i, t^(-(3:ℝ)/4)*‖A.jetLp 3‖ := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp; ring

section Bounded

variable [FiniteDimensional ℝ V]

theorem field_sup_bound (A : SmoothL2Field V) x :
    ‖A.field x‖ ≤ ‖finiteField A‖ := by
  simpa [finiteField_apply] using (finiteField A).norm_coe_le_norm x

theorem average_field_hasDerivAt {t} (ht : 0 < t) (A : SmoothL2Field V) x :
    HasDerivAt (fun s => average s A.field x) ((1/4:ℝ) • secondAverage t A.field x) t :=
  average_hasDerivAt ht A.field A.smooth ‖finiteField A‖ ‖finiteField A.derivative‖
    ‖finiteField A.derivative.derivative‖ (field_sup_bound A)
    (field_sup_bound A.derivative) (field_sup_bound A.derivative.derivative) x

theorem scaledAverage_field_hasDerivAt {t} (ht : 0 < t) (A : SmoothL2Field V) x :
    HasDerivAt (fun s => scaledAverage s A.field x) ((1/4:ℝ) • secondAverage t A.field x) t := by
  apply (average_field_hasDerivAt ht A x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact scaledAverage_eq hs A.field x

theorem average_field_first_bound (A : SmoothL2Field V) a x :
    ‖average 1 (fderiv ℝ A.field · a) x‖ ≤ lowCost*‖a‖*‖A.toLp‖ := by
  simpa [field_norm] using average_first_L2_bound A.field A.smooth A.memLp
    ‖finiteField A‖ ‖finiteField A.derivative‖ (field_sup_bound A) (field_sup_bound A.derivative) a x

theorem average_field_second_bound {t} (ht : 0 < t)
    (A : SmoothL2Field V) W (hW : ∀ x, ‖A.field x‖ ≤ W) a b x :
    ‖average t (fun z => fderiv ℝ (fderiv ℝ A.field · b) z a) x‖ ≤
      (10*(2:ℝ)^((3:ℝ)/2))*t⁻¹*‖a‖*‖b‖*W :=
  average_second_bound ht A.field A.smooth W ‖finiteField A.derivative‖
    ‖finiteField A.derivative.derivative‖ hW (field_sup_bound A.derivative)
    (field_sup_bound A.derivative.derivative) a b x

end Bounded

theorem secondAverage_eq_laplacian {t} (ht : 0 < t)
    (A : SmoothL2Field ℝ) x :
    secondAverage t A.field x = average t (Δ A.field) x := by
  rw [(show (Δ A.field) = fun y => ∑ i,
      ((A.directionalField (axis i)).directionalField (axis i)).field y by
      funext y
      exact laplacian_eq_coordinate_sum A.field A.smooth y), average_sum ht _ (fun i => ((A.directionalField (axis i)).directionalField (axis i)).memLp)]
  rfl

end EulerWholeSpaceGaussian
