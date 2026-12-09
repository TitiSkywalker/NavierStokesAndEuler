module

public import Euler.GevreyOrderZero
public import Euler.EulerCorrectionEquation
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-! Exact transport/order-zero splitting of the constructed correction source and its actual pressure. -/

noncomputable section

namespace EulerGevreyOrderZero

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerH6Nonlinear EulerH6Pressure EulerJetProductBounds
  EulerPacketWeights EulerSobolevGevreyOperators EulerSobolevCoefficientPressure EulerVectorCylinder
  EulerCorrectionOperators EulerSobolevTransport
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance splitGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance splitSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance splitBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- Exact splitting of the actual nonlinear increment into top transport plus the order-zero source. -/
theorem correction_split_identity {s} hs
    L hL
    (C0 : SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    background e r :
    r + linearize (eulerBilinear period hs L hL C) (C0.comp (truncateOperator period s)) background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background+e) e +
        orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) := by
  exact (show r + linearize (eulerBilinear period hs L hL C) (C0.comp (truncateOperator period s)) background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background+e) e +
        (r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
          algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
            algebraicBilinear period hs C e e) by
      simp [linearize_apply, eulerBilinear, add_apply, map_add, ContinuousLinearMap.comp_apply]
      abel).trans (congrArg (transportBilinear period hs L hL (background+e) e + ·) (show orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) =
      r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
        algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
          algebraicBilinear period hs C e e by
      simp [orderZeroSource, backgroundDrift, algebraicAt, transportBilinear_apply,
        algebraicBilinear_apply, coordinateProduct_apply]).symm)

/-- Actual finite weighted Sobolev norms are invariant under sign. -/
theorem weightedNorm_neg {s} q N (hN : N+q ≤ s) ρ (u : SobolevSpace period s) :
    weightedNorm period q N ρ (-u) = weightedNorm period q N ρ u := by
  apply sum_congr rfl
  intro n hn
  congr 1
  unfold blockNorm
  apply sum_congr rfl
  intro r hr
  rw [levelNorm_eq_words, levelNorm_eq_words]
  apply sum_congr rfl
  intro w _
  have hnr : n+r ≤ s := by have := mem_range.1 hn; have := mem_range.1 hr; omega
  simp only [toJet_word period (-u) hnr, toJet_word period u hnr]
  change ‖-u.val ⟨⟨n+r, by omega⟩,w⟩‖ = ‖u.val ⟨⟨n+r, by omega⟩,w⟩‖
  exact norm_neg _

/-- The solver's actual raw source has exactly the transport/order-zero decomposition used by the energy estimate. -/
theorem correctionData_rawSource_split {s} {T} [TopologicalSpace T]
    (D : CorrectionData period s T) hs t e :
    D.rawSource period hs t e =
      transportBilinear period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation t+e) e +
      orderZeroSource period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
        (coefficientSobolevOperator period (D.linear.jet t))
        (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
        (D.approximation t) (D.residual t) (truncateOperator period s e) :=
  correction_split_identity period hs _ _ _ _ _ _ _

end EulerGevreyOrderZero
