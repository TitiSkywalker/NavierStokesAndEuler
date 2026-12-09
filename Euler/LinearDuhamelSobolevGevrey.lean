module

public import Euler.LinearDuhamelFrozenGevrey
public import Euler.ParameterSobolevGevreyAt
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Subtype.Order
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-!
# The forward estimate in actual fixed-Sobolev external-word blocks

The normalized Duhamel solution satisfies the constructed frozen equation.
Its inverse at the base point is literally Id. Applying the finite base-order
inverse estimate and then the external-word recurrence gives one factorial
shift at the same input/output radius. Every constant is a fixed polynomial
in the coefficient, data, propagator and time-length constants when q is fixed.
-/

noncomputable section

namespace EulerLinearDuhamel

open Set ContinuousLinearMap EulerContinuousTimeIntegral EulerContinuousTimeWeight
  EulerGevrey EulerParameterWordGevrey
open scoped ContDiff

/-- The once-enlarged coefficient amplitude for the frozen equation at fixed base order. -/
def forwardSobolevAmplitude (ι : Type*) [Fintype ι] (q : ℕ) (T C CB Rc : ℝ) : ℝ :=
  sobolevCoefficientAmplitude ι q Rc (frozenAmplitude T C CB)

/-- A fixed polynomial cost for the source's forward Hq external-word estimate. -/
def forwardSobolevCost (ι : Type*) [Fintype ι] (q : ℕ) (T C A D CB Rc : ℝ) : ℝ :=
  1+sobolevInverseCost 1 (forwardSobolevAmplitude ι q T C CB Rc) q *
    (forwardSobolevAmplitude ι q T C CB Rc+C*A+C*T*D)

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T) (B : P → C(Icc (0 : ℝ) T,E →L[ℝ] E))
  (U : ∀ x, Evolution T hT (B x))
  (g : C(Icc (0 : ℝ) T,ℝ)) (hg : ∀ t, 0 < g t)
  (f : P → C(Icc (0 : ℝ) T,E)) (a₀ : P → E)

local instance instNormedAddCommGroupContinuousLinearMapRealId_euler_LinearDuhamelSobolevGevrey : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapId_euler_LinearDuhamelSobolevGevrey : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNat_euler_LinearDuhamelSobolevGevrey : NormedAddCommGroup C(Icc (0 : ℝ) T,E) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNat_euler_LinearDuhamelSobolevGevrey : NormedSpace ℝ C(Icc (0 : ℝ) T,E) := inferInstance
local instance instNormedAddCommGroupContinuousMapElemRealIccOfNatContinuousLinearMapId_euler_LinearDuhamelSobolevGevrey : NormedAddCommGroup C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousMapElemIccOfNatContinuousLinearMapId_euler_LinearDuhamelSobolevGevrey : NormedSpace ℝ C(Icc (0 : ℝ) T,E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupContinuousLinearMapRealIdContinuousMapElemIccOfNat_euler_LinearDuhamelSobolevGevrey : NormedAddCommGroup (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdContinuousMapElemIccOfNat_euler_LinearDuhamelSobolevGevrey : NormedSpace ℝ (C(Icc (0 : ℝ) T,E) →L[ℝ] C(Icc (0 : ℝ) T,E)) := inferInstance

include hd in
/-- The actual fixed-Hq block of the forward solution gains just one shift,
with an unchanged radius and with H3 used only at the base parameter. -/
theorem weightedSolution_block_gevrey_at
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) (ha₀ : ContDiff ℝ ∞ a₀)
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 1)
    C A D CB Rc R (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB)
    (hRc : 0 ≤ Rc)
    (hR : 2*forwardSobolevCost ι q T C A D CB Rc*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    (hBb : ∀ n y, ‖iteratedFDeriv ℝ n B y‖ ≤ CB*majorant Rc 0 n)
    x (hU : ∀ t s, s ≤ t → ‖(U x).propagator t s‖ ≤ C*g t/g s)
    d (hforce : ∀ n, block directions q f n x ≤ D*majorant R d n)
    (hinitial : ∀ n, block directions q a₀ n x ≤ A*majorant R d n)
    n :
    block directions q (fun y => (U y).weightedSolution g hg (f y) (a₀ y)) n x ≤
      majorant R (d+1) n := by
  let Aₓ := frozenOperator T hT B U g hg x
  let Fₓ := frozenForcing T hT B U g hg f a₀ x
  let u := fun y => (U y).weightedSolution g hg (f y) (a₀ y)
  let CF := forwardSobolevAmplitude ι q T C CB Rc
  let DF := C*A+C*T*D
  let M := forwardSobolevCost ι q T C A D CB Rc
  have hE : 0 ≤ frozenAmplitude T C CB := by unfold frozenAmplitude; positivity
  have hCF : 0 ≤ CF := sobolevCoefficientAmplitude_nonneg q Rc (frozenAmplitude T C CB) hRc hE
  have hDF : 0 ≤ DF := by dsimp [DF]; positivity
  have hF : 0 ≤ sobolevInverseCost 1 CF q := sobolevInverseCost_nonneg 1 CF zero_le_one hCF q
  have hG : M = 1+sobolevInverseCost 1 CF q*(CF+DF) := by grind [forwardSobolevCost]
  have hAₓ : ContDiff ℝ ∞ Aₓ := frozenOperator_contDiff T hT B U g hg hB x
  have hAb : ∀ j y, ‖iteratedFDeriv ℝ j Aₓ y‖ ≤ frozenAmplitude T C CB*majorant Rc 0 j :=
    frozenOperator_bound T hT B U g hg hB hg₀ C CB Rc hC hCB hRc hBb x hU
  exact block_inverse_gevrey_at directions q Aₓ u Fₓ hAₓ (weightedSolution_contDiff T hT B U g hg f a₀ hB hf ha₀ : ContDiff ℝ ∞ u) (frozenForcing_contDiff T hT B U g hg f a₀ hf ha₀ x : ContDiff ℝ ∞ Fₓ)
    (frozenOperator_equation T hT B U g hg f a₀ x) x
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T,E))
    (fun v => by change Aₓ x v = v; rw [show Aₓ x = ContinuousLinearMap.id ℝ _ from
      frozenOperator_self T hT B U g hg x]; rfl)
    1 CF CF DF M (sobolevCoefficientRadius ι Rc) R hCF hDF (show 1 ≤ M by
        rw [hG]
        exact le_add_of_nonneg_right (mul_nonneg hF (add_nonneg hCF hDF))) (show sobolevInverseCost 1 CF q*CF ≤ M by
        rw [hG]
        linarith [mul_nonneg hF hDF]) (show sobolevInverseCost 1 CF q*DF ≤ M by
        rw [hG]
        linarith [mul_nonneg hF hCF])
    (sobolevCoefficientRadius_nonneg Rc hRc) hR norm_id_le (baseSize_of_tensor_bound directions hd q Aₓ hAₓ Rc (frozenAmplitude T C CB) hRc hE hAb x : baseSize directions q Aₓ x ≤ CF) (fun j ↦ show coefficientBlock directions q Aₓ (j+1) x ≤
      CF*(sobolevCoefficientRadius ι Rc^(j+1)*((j+1).factorial : ℝ)^2) by
        simpa [majorant, Nat.add_zero, CF, forwardSobolevAmplitude] using coefficientBlock_of_tensor_bound directions hd q Aₓ hAₓ
          Rc (frozenAmplitude T C CB) hRc hE hAb (j+1) x) d (frozenForcing_block_bound T hT B U g hg directions q f a₀ hf ha₀ hg₀ C A D R hC x hU d hforce hinitial : ∀ j, block directions q Fₓ j x ≤ DF*majorant R d j) n

end EulerLinearDuhamel
