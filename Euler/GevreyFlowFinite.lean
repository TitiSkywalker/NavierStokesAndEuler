module

public import Euler.GevreyGeneratingDerivatives
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Finite-order small-flow estimates.  The only evolution input is the
literal integral (or, in the final theorem, differential) equation for
the actual spatial derivatives.  The nonlinear majorant is derived here
from Faà di Bruno; no bound on the flow derivatives is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Interval

namespace EulerGevreyFlowFinite
open scoped BigOperators ContDiff Interval

open EulerGevreyGeneratingComposition EulerGevreyGeneratingDerivatives
  EulerGevreyFlowBootstrap

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem derivativeSum_continuousOn (f : ℝ → E → F) N z T x
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (f t) x) (Icc 0 T)) :
    ContinuousOn (fun t => derivativeSum (f t) N z x) (Icc 0 T) := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  exact continuousOn_finsetSum _ fun n hn => ((hc n hn).norm.div_const _).mul_const _

theorem derivativeSum_zero N z x :
    derivativeSum (0 : E → F) N z x = 0 := by
  simp [derivativeSum, generatingSum, normalizedJet, ftaylorSeries]

theorem derivativeSum_le_integral [CompleteSpace F]
    f (v : ℝ → E → F) N z t x
    (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hc : ∀ n ∈ Finset.Icc 1 N,
      ContinuousOn (fun s => iteratedFDeriv ℝ n (v s) x) (Icc 0 t))
    (heq : ∀ n ∈ Finset.Icc 1 N,
      iteratedFDeriv ℝ n f x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x) :
    derivativeSum f N z x ≤ ∫ s in 0..t, derivativeSum (v s) N z x := by
  unfold derivativeSum generatingSum normalizedJet ftaylorSeries
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_le_sum
    intro n hn
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, heq n hn]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz n)
    exact div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm ht)
      (sq_nonneg _)
  · intro n hn
    exact (((hc n hn).norm.div_const _).mul_const _).intervalIntegrable_of_Icc ht

variable [CompleteSpace E]

/-- Uniform finite-order bound for a genuine flow displacement, from its
actual differentiated integral equation.  The smallness condition and the
resulting radius are independent of N. -/
theorem flow_generating_sum_bound
    (ψ b : ℝ → E → E) (N : ℕ) T B R
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hψ : ∀ t ∈ Icc 0 T, ContDiff ℝ N (ψ t))
    (hb : ∀ t ∈ Icc 0 T, ContDiff ℝ N (b t)) (hψ0 : ψ 0 = 0)
    (hbjet : ∀ t ∈ Icc 0 T, ∀ y, ∀ n ∈ Finset.Icc 1 N,
      ‖iteratedFDeriv ℝ n (b t) y‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hcψ : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (ψ t) x) (Icc 0 T))
    (hcv : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T))
    (heq : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Icc 0 T, ∀ x,
      iteratedFDeriv ℝ n (ψ t) x =
        ∫ s in 0..t, iteratedFDeriv ℝ n (b s ∘ (id+ψ s)) x) :
    ∀ t ∈ Icc 0 T, ∀ x,
      derivativeSum (ψ t) N ((4*R)⁻¹) x ≤ B*t := by
  intro t ht x
  have hz : 0 ≤ (4*R)⁻¹ := by positivity
  have hfc := derivativeSum_continuousOn ψ N ((4*R)⁻¹) T x (fun n hn => hcψ n hn x)
  apply (rational_integral_bootstrap
    (fun s => derivativeSum (ψ s) N ((4*R)⁻¹) x) T B R hT hB hR hsmall hfc (show derivativeSum (ψ 0) N ((4*R)⁻¹) x = 0 by rw [hψ0, derivativeSum_zero]) ?_ t ht).1
  intro s hs hA
  have hC := hfc.mono (Icc_subset_Icc_right hs.2)
  apply (derivativeSum_le_integral (ψ s) (fun r => b r ∘ (id+ψ r))
      N ((4*R)⁻¹) s x hs.1 hz
      (fun n hn => (hcv n hn x).mono (Icc_subset_Icc_right hs.2))
      (fun n hn => heq n hn s hs x)).trans
  apply intervalIntegral.integral_mono_on hs.1
    ((derivativeSum_continuousOn (fun r => b r ∘ (id+ψ r))
        N ((4*R)⁻¹) s x (fun n hn => (hcv n hn x).mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1) ((show ContinuousOn
      (fun r => rationalRate B R ((4*R)⁻¹) (derivativeSum (ψ r) N ((4*R)⁻¹) x))
      (Icc 0 s) by
        unfold rationalRate
        exact (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add hC))).div
          (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add hC))) (show ∀ r ∈ Icc 0 s,
      1-R*((4*R)⁻¹+derivativeSum (ψ r) N ((4*R)⁻¹) x) ≠ 0 by
              intro r hr
              have hh := hA r hr
              linarith)).intervalIntegrable_of_Icc hs.1)
  intro r hr
  have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans hs.2⟩
  exact derivativeSum_comp_id_add_le (ψ r) (b r) N ((4*R)⁻¹) B R x hz hB hR.le
    (hψ r hrT).contDiffAt (hb r hrT).contDiffAt
    (hbjet r hrT _) (lt_of_le_of_lt (hA r hr) (by norm_num))

omit [CompleteSpace E] in
/-- Extracting one term from the same finite sum gives a single fixed
Gevrey radius, rather than a radius enlarged at each derivative order. -/
theorem derivative_bound_of_generating_sum (f : E → F) N n R A
    x (hR : 0 < R) (hn : n ∈ Finset.Icc 1 N)
    (hbound : derivativeSum f N ((4*R)⁻¹) x ≤ A) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ A*(4*R)^n*(n.factorial : ℝ)^2 := by
  have hm := mul_le_mul_of_nonneg_right (((fun z
      hz ↦ show ‖iteratedFDeriv ℝ n f x‖/(n.factorial : ℝ)^2*z^n ≤ derivativeSum f N z x by
         unfold derivativeSum generatingSum normalizedJet ftaylorSeries
         exact Finset.single_le_sum
           (fun j _ => mul_nonneg
             (div_nonneg (norm_nonneg (iteratedFDeriv ℝ j f x)) (sq_nonneg (j.factorial : ℝ)))
             (pow_nonneg hz j)) hn) ((4*R)⁻¹) (by positivity)).trans hbound) (pow_nonneg (show 0 ≤ 4*R by positivity) n)
  rw [mul_assoc, (show ((4*R)⁻¹)^n*(4*R)^n = 1 by rw [← mul_pow, inv_mul_cancel₀ (show 4*R ≠ 0 by positivity), one_pow]), mul_one] at hm
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)^2)).1 hm

/-- The integral equation used above follows from the actual within-time
derivative identity on the closed interval, including a degenerate end. -/
theorem jet_integral_of_hasDerivWithinAt
    (ψ v : ℝ → E → E) n T (hψ0 : ψ 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (v t) x) (Icc 0 T) t)
    (hc : ∀ x, ContinuousOn (fun t => iteratedFDeriv ℝ n (v t) x) (Icc 0 T))
    t (ht : t ∈ Icc 0 T) x :
    iteratedFDeriv ℝ n (ψ t) x = ∫ s in 0..t, iteratedFDeriv ℝ n (v s) x := by
  simpa [hψ0, iteratedFDeriv_zero, Pi.zero_apply, sub_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (fun s hs => (hd s ⟨hs.1,hs.2.trans ht.2⟩ x).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2) : ContinuousOn (fun s => iteratedFDeriv ℝ n (ψ s) x) (Icc 0 t))
      (fun s hs => (hd s ⟨hs.1.le,(hs.2.trans_le ht.2).le⟩ x).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      (((hc x).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm

/-- The finite flow bound using genuine time derivatives of the spatial
jets, with no independent integral-equation assumption. -/
theorem flow_generating_sum_bound_of_jet_derivative
    (ψ b : ℝ → E → E) (N : ℕ) T B R
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hψ : ∀ t ∈ Icc 0 T, ContDiff ℝ N (ψ t))
    (hb : ∀ t ∈ Icc 0 T, ContDiff ℝ N (b t)) (hψ0 : ψ 0 = 0)
    (hbjet : ∀ t ∈ Icc 0 T, ∀ y, ∀ n ∈ Finset.Icc 1 N,
      ‖iteratedFDeriv ℝ n (b t) y‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hd : ∀ n ∈ Finset.Icc 1 N, ∀ t ∈ Icc 0 T, ∀ x,
      HasDerivWithinAt (fun s => iteratedFDeriv ℝ n (ψ s) x)
        (iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T) t)
    (hcv : ∀ n ∈ Finset.Icc 1 N, ∀ x,
      ContinuousOn (fun t => iteratedFDeriv ℝ n (b t ∘ (id+ψ t)) x) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ∀ x, derivativeSum (ψ t) N ((4*R)⁻¹) x ≤ B*t := by
  apply flow_generating_sum_bound ψ b N T B R hT hB hR hsmall hψ hb hψ0 hbjet
  · exact fun n hn x t ht => (hd n hn t ht x).continuousWithinAt
  · exact hcv
  · intro n hn t ht x
    exact jet_integral_of_hasDerivWithinAt ψ (fun s => b s ∘ (id+ψ s))
      n T hψ0 (hd n hn) (hcv n hn) t ht x

end EulerGevreyFlowFinite
