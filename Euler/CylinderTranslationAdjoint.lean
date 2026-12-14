module
public import Euler.LpCylinderTranslation
import Euler.MeanGradientTestSpace
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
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
public import Euler.TimeLpBoundedMap
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The adjoint of the genuine mixed cylinder translation is its inverse. -/

noncomputable section

namespace EulerLpCylinderTranslation

open ContinuousLinearMap InnerProductSpace EulerLiftedGradientSpace

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem translate_adjoint (a : LiftTangent) :
    ((translate (V := V) P a).toContinuousLinearMap).adjoint =
      (translate P (-a)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,translate P a v⟫_ℝ = ⟪translate P (-a) u,v⟫_ℝ
  simpa only [translate_add,add_neg_cancel,translate_zero] using
    (translate (V := V) P a).inner_map_map (translate P (-a) u) v

end EulerLpCylinderTranslation

namespace EulerTimeLpBoundedMap

open Set MeasureTheory ContinuousLinearMap EulerTimeLp EulerVolterraConvolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual continuous-time embedding commutes with bounded spatial maps. -/
theorem pathLp_timeLift (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : C(Icc (0 : ℝ) T,E)) :
    pathLp T hT ((A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) f) =
      timeLift T A (pathLp T hT f) := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT ((A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) f),
    timeLift_ae T A (pathLp T hT f),pathLp_ae T hT f] with t hl hr hf
  rw [hl,hr,hf]
  rfl

end EulerTimeLpBoundedMap
