module
public import Euler.PacketPointJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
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
import Euler.EulerProof
import Euler.PacketResidualGrades
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-! The known forcing at a recursive grade uses only previously constructed coefficients. -/

noncomputable section

namespace EulerPacketPointJets

open EulerSmoothLimit EulerFiniteGrades InnerProductSpace

def history (p : ℕ) (u : ℕ → VectorJet) (previousCorrector : VectorJet) (i : ℕ) : VectorJet :=
  if i<p then u i else if i=p then previousCorrector else 0

/-- No unspecified coefficient at or above p enters the known part. -/
theorem history_congr (p : ℕ) (u v : ℕ → VectorJet) (c : VectorJet)
    (huv : ∀ i<p, u i=v i) : history p u c=history p v c := by
  funext i
  by_cases hi : i<p
  · simp only [history, hi, huv i hi]
  · simp only [history, hi, ite_false]

end EulerPacketPointJets
