module

public import Euler.LpDerivativeBundling
public import Euler.LpDominatedConvergence
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics

@[expose] public section

/-! Differentiating an actual L²-valued family by dominated ordinary derivatives. -/

noncomputable section


namespace EulerLpDerivative

open MeasureTheory Filter
open scoped Topology

variable {X P V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (μ : Measure X)

/-- A pointwise derivative and a square-integrable increment bound give a genuine L² Fréchet derivative. -/
theorem hasFDerivAt_of_dominated (U : P → Lp V 2 μ) (F : P → X → V)
    (hU : ∀ a, U a =ᵐ[μ] F a) D
    (hpoint : ∀ᵐ x ∂μ, HasFDerivAt (F · x) (D x) 0)
    M (hM : MemLp M 2 μ) (hM0 : ∀ᵐ x ∂μ, 0 ≤ M x)
    (hbound : ∀ᶠ a in 𝓝 (0 : P), ∀ᵐ x ∂μ, ‖F a x-F 0 x‖ ≤ M x*‖a‖) :
    HasFDerivAt U (derivativeMap μ D) 0 := by
  let R : P → Lp V 2 μ := fun a => ‖a‖⁻¹ • (U a-U 0-derivativeMap μ D a)
  let r : P → X → V := fun a x => ‖a‖⁻¹ • (F a x-F 0 x-D x a)
  apply hasFDerivAt_iff_tendsto.2
  simpa [R, sub_zero, norm_smul, norm_zero,
    Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))] using ((show Tendsto R (𝓝 (0 : P)) (𝓝 (0 : Lp V 2 μ)) by
        apply EulerLpConvergence.tendsto_of_dominated μ R 0 r (fun _ => 0) (fun a ↦ show R a =ᵐ[μ] r a by
            filter_upwards [Lp.coeFn_smul (‖a‖⁻¹) (U a-U 0-derivativeMap μ D a),
              Lp.coeFn_sub (U a-U 0) (derivativeMap μ D a), Lp.coeFn_sub (U a) (U 0),
              hU a, hU 0, derivativeMap_ae μ D a] with x hs hss hA ha hB hd
            change (‖a‖⁻¹ • (U a-U 0-derivativeMap μ D a)) x = _
            simp [Pi.smul_apply, Pi.sub_apply] at hs hss hA
            rw [hs, hss, hA, ha, hB, hd]) (Lp.coeFn_zero V 2 μ : (0 : Lp V 2 μ) =ᵐ[μ] (fun _ => (0 : V)))
          (fun x => M x + ‖D x‖) (hM.add (Lp.memLp D).norm)
        · filter_upwards [hbound] with a ha
          filter_upwards [ha, hM0] with x hx hm
          rw [sub_zero]
          change ‖‖a‖⁻¹ • (F a x-F 0 x-D x a)‖ ≤ M x+‖D x‖
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg a))]
          by_cases hz : ‖a‖ = 0
          · simp [hz, inv_zero, zero_mul]
            exact add_nonneg hm (norm_nonneg _)
          · calc
                _ ≤ ‖a‖⁻¹ * (‖F a x-F 0 x‖+‖D x a‖) :=
                  mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.2 (norm_nonneg a))
                _ ≤ ‖a‖⁻¹ * (M x*‖a‖+‖D x‖*‖a‖) :=
                  mul_le_mul_of_nonneg_left (add_le_add hx ((D x).le_opNorm a))
                    (inv_nonneg.2 (norm_nonneg a))
                _ = M x+‖D x‖ := by field_simp
        · filter_upwards [hpoint] with x hx
          apply tendsto_zero_iff_norm_tendsto_zero.2
          simpa [r, sub_zero, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))] using (hasFDerivAt_iff_tendsto.1 hx)).norm)

end EulerLpDerivative
