module
import Euler.PacketProfileRecursion
public import Euler.TransversePacketData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Probability.Kernel.Defs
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
import Euler.PacketKnownGrade
import Euler.PacketPeriodicPotential
import Euler.PacketSlicedResidual
import Euler.TransverseBoundedGeometry
public import Euler.PacketConstructedPiola
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The given inverse deformation defines the exact equivalences used by the Piola packet construction. -/

noncomputable section

namespace EulerTransversePacketProvider.Data

open Set EulerSmoothLimit EulerPacketPointJets EulerPacketProfileRecursion
  EulerLiftedGradientSpace EulerPacketConstructedPiola

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

def deformationEquiv (t : Icc (0 : ℝ) D.T) (x : Space) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.equivOfInverse (D.F.field t x) (D.FInv.field t x)
    (D.inverse_left t x) (D.inverse_right t x)

@[simp] theorem deformationEquiv_coe (t : Icc (0 : ℝ) D.T) (x : Space) :
    (D.deformationEquiv t x).toContinuousLinearMap = D.F.field t x := rfl

@[simp] theorem deformationEquiv_symm_coe (t : Icc (0 : ℝ) D.T) (x : Space) :
    (D.deformationEquiv t x).symm.toContinuousLinearMap = D.FInv.field t x := rfl

@[simp] theorem deformationEquiv_normal (t : Icc (0 : ℝ) D.T) :
    EulerPacketConstructedPiola.normal (D.deformationEquiv t) D.m₀ = D.normal.field t := rfl

theorem initialNormal_ne_zero : D.m₀ ≠ 0 := by
  intro h
  have hn := D.m₀_unit
  rw [h,norm_zero] at hn
  exact zero_ne_one hn

end EulerTransversePacketProvider.Data
