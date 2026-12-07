module

public import Euler.FieldTowerPhysicalContinuity
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

/-! A genuine determinant-one flow transports continuous spatial L² paths
through its actual inverse, preserving the norm exactly. -/

noncomputable section

namespace EulerFlowL2Transport

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport

def inverseHomeomorph (X Y : Vector3 → Vector3)
    (hYX : Function.LeftInverse Y X) (hXY : Function.RightInverse Y X)
    (hX : Continuous X) (hY : Continuous Y) : Vector3 ≃ₜ Vector3 where
  toFun := X
  invFun := Y
  left_inv := hYX
  right_inv := hXY
  continuous_toFun := hX
  continuous_invFun := hY

theorem inverse_measurePreserving (X Y : Vector3 → Vector3)
    (F : Vector3 → Vector3 →L[ℝ] Vector3)
    (hX : ∀ x, HasFDerivAt X (F x) x)
    (hYX : Function.LeftInverse Y X) (hXY : Function.RightInverse Y X)
    (hY : Continuous Y) (hdet : ∀ x, (F x).det=1) :
    MeasurePreserving Y volume volume := by
  let e := inverseHomeomorph X Y hYX hXY
    (continuous_iff_continuousAt.mpr (fun x => (hX x).continuousAt)) hY
  have hm : MeasurePreserving e.toMeasurableEquiv volume volume :=
    EulerDeformationVolume.measurePreserving_of_det_one volume X F hX
      ⟨hYX.injective,hXY.surjective⟩ hdet
  exact MeasurePreserving.symm e.toMeasurableEquiv hm

variable {K E : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
  (X Y : K → Vector3 → Vector3) (F : K → Vector3 → Vector3 →L[ℝ] Vector3)
  (hX : ∀ t x, HasFDerivAt (X t) (F t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hY : Continuous (Function.uncurry Y)) (hdet : ∀ t x, (F t x).det=1)

def inversePath : C(K,C(Vector3,Vector3)) :=
  (⟨Function.uncurry Y,hY⟩ : C(K × Vector3,Vector3)).curry

include hX hYX hXY hY hdet in
theorem inversePath_measurePreserving (t : K) :
    MeasurePreserving (inversePath Y hY t) volume volume :=
  inverse_measurePreserving (X t) (Y t) (F t) (hX t) (hYX t) (hXY t)
    (Continuous.uncurry_left t hY) (hdet t)

end EulerFlowL2Transport
