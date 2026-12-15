module
public import Euler.PacketLowGrades
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Analysis.BoxIntegral.Partition.Additive
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Euler.FiniteGradeAssembly
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The coefficient equations of the literal assembled packet give the force in (14). -/

noncomputable section

namespace EulerPacketResidual

open Finset EulerFiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

theorem assembled_fast_pressure (N p : ℕ) (hp : p ≤ N)
    (H : Q →ₗ[ℝ] W) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i)=0) :
    H (assemble N q π (p+1)) = H (π p) := by
  by_cases h : p+1 ≤ N
  · rw [assemble_interior N (p+1) (by omega) h, Nat.add_sub_cancel, map_add,
      hq (p+1) h, zero_add]
  · have hpN : p=N := by omega
    rw [hpN, assemble_last]

/-- Both pressure contributions and the final corrector are retained in this identity. -/
theorem coefficient_assembled (N p : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b c : ℕ → V) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i)=0) :
    coefficient (N+1) L G H B C (assemble N (fun i => a i+b i) c) (assemble N q π) p =
      (L (a p)+H (π p)) + (L (b p)+G (q p)) + (L (c (p-1))+G (π (p-1))) +
      convolution (N+1) B (assemble N (fun i => a i+b i) c)
        (assemble N (fun i => a i+b i) c) p +
      convolution (N+1) C (assemble N (fun i => a i+b i) c)
        (assemble N (fun i => a i+b i) c) (p+1) := by
  unfold coefficient shiftDown
  rw [truncate_of_le (N+1) p _ (by omega), truncate_of_le (N+1) p _ (by omega),
    truncate_of_le (N+1) (p+1) _ (by omega),
    truncate_of_le (2*(N+1)) (p+1) _ (by omega),
    assemble_interior N p hp hpN, assemble_interior N p hp hpN,
    assembled_fast_pressure N p hpN H q π hq]
  simp only [map_add]
  abel

theorem coefficient_zero_grade (N : ℕ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (q : ℕ → Q)
    (hu0 : u 0=0) (hq0 : G (q 0)=0) (hq1 : H (q 1)=0) :
    coefficient (N+1) L G H B C u q 0=0 := by
  rw [coefficient_eq_diagonal (N+1) 0 (by omega)]
  simp [hu0, hq0, hq1, sum_range_succ]

end EulerPacketResidual
