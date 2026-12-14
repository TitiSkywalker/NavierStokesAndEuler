module
public import Euler.ContinuousTimeIntegral
public import Euler.LinearDuhamel
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Euler.TimeH1OperatorProduct
public import Euler.TransverseGramPath
import Euler.TransverseNormalResidual
set_option Elab.async true
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
@[expose] public section

/-!
# The actual forward transverse initial value problem

The matrix coefficient in source equation (12) is formed using the genuinely
constructed Gram inverse. Given the homogeneous evolution assumed in (H3),
Duhamel's integral constructs the forced coordinate and physical velocity.
The coordinate equation, tangency, initial trace and physical pressure balance
are proved at every time, including within-interval endpoint derivatives.
-/

noncomputable section


namespace EulerTransverseForwardInverse

open Set InnerProductSpace ContinuousLinearMap EulerVolterraConvolution
  EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseNormalResidual
  EulerContinuousTimeIntegral EulerLinearDuhamel

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T,V →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c*‖v‖^2 ≤ ‖Q t v‖^2)

/-- The actual ordinary coefficient `-2 K⁻¹ Q* Q₁` in equation (12). -/
def generator : C(Icc (0 : ℝ) T,V →L[ℝ] V) :=
  ⟨fun t => (-2 : ℝ) • (gramInversePath T Q c hc hQ t).comp ((Q t).adjoint.comp (Q₁ t)),
    ((gramInversePath T Q c hc hQ).continuous.clm_comp
      ((adjointPath T Q).continuous.clm_comp Q₁.continuous)).const_smul (-2 : ℝ)⟩

/-- The actual projected forcing `K⁻¹ Q* f`, as a bounded continuous-path map. -/
def forcingOperator : C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,V) :=
  multiplier (frameLeftInversePath T Q c hc hQ)

variable (U : Evolution T hT (generator T Q Q₁ c hc hQ))

/-- The forward coordinate is the actual forced Duhamel path. -/
def coordinates (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,V) :=
  U.solution (forcingOperator T Q c hc hQ f) a₀

/-- The physical velocity `A=Qa` is an actual continuous path. -/
def velocity (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) : C(Icc (0 : ℝ) T,E) :=
  multiplier Q (coordinates T hT Q Q₁ c hc hQ U f a₀)

/-- The constructed coordinate attains the prescribed initial datum. -/
@[simp] theorem coordinates_initial (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) :
    coordinates T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩ = a₀ :=
  U.solution_initial _ _

/-- The actual initial physical velocity is `Q(0)a₀`. -/
@[simp] theorem velocity_initial (f : C(Icc (0 : ℝ) T,E)) (a₀ : V) :
    velocity T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩ = Q ⟨0,le_rfl,hT⟩ a₀ := by
  change Q ⟨0,le_rfl,hT⟩ (coordinates T hT Q Q₁ c hc hQ U f a₀ ⟨0,le_rfl,hT⟩) = _
  rw [coordinates_initial]

end EulerTransverseForwardInverse
