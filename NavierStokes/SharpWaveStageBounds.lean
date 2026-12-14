module
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Topology.ContinuousMap.Polynomial
import NavierStokes.PhysicalGraphBounds
import NavierStokes.SharpPhysicalCarrier
import NavierStokes.SharpPhysicalPhase
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

noncomputable section
namespace NavierStokes.PhysicalStageBounds.WaveData
open Set Function Filter ProblemStatement
open SharpPhysicalCarrier
open scoped Topology ContDiff BigOperators

private theorem nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

variable {h : ℝ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I K J : Type*}

private theorem common_loss_bound {α σ q C : ℝ} {m k : ℕ}
    (hh : 0 ≤ h) (hσ : -(2*CoordinateAlgebra.A h) ≤ σ) (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 ≤ C) (hkm : k ≤ m+1) (N : ℕ) :
    C*q^(h*α+σ-(k:ℝ)*derivativeCost h)*(1+|Real.log q|)^N ≤
      C*q^(h*α-physicalLoss h m)*(1+|Real.log q|)^N := by
  have hcost : 0 ≤ derivativeCost h := by unfold derivativeCost; linarith
  have hk : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hkm
  have he : h*α-physicalLoss h m ≤ h*α+σ-(k:ℝ)*derivativeCost h := by
    unfold physicalLoss
    nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq hq1 he) hC) (by positivity)

end NavierStokes.PhysicalStageBounds.WaveData
