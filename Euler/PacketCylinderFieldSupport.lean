module
public import Euler.PacketCylinderField
public import Euler.LpCylinderPaths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Mathlib.Algebra.Lie.Basic
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! Support of a raw packet witness is exactly support of its actual L² path. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerCylinderSmoothOrbit
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerLpSupportedSubspace EulerMetricTransport

variable {P T : ℝ} [Fact (0 < P)] {raw : EulerPacketProfileRecursion.VectorField}
  (G : Field P T raw) (S : Set Space) (hS : MeasurableSet S)

theorem supported_of_raw_zero
    (h : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t,(x,θ)) = 0)
    (t : Icc (0 : ℝ) T) : G.path t ∈ Supported P Space S hS := by
  apply (mem_supportedSpace_ae (liftMeasure P) (spatialSet P S)
    (spatialSet_measurable P S hS) (G.path t)).mpr
  filter_upwards [pointField_ae P G.path G.orbit t] with z hz hzs
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective z.2
  have he := G.raw_eq t z.1 θ
  rw [hθ] at he
  exact hz.trans (he.symm.trans (h t z.1 hzs θ))

end EulerPacketCylinderField.Field
