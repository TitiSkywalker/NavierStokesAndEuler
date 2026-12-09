module

public import Euler.LpDominatedConvergence
public import Euler.MeanL2Scaling
public import Aesop.BuiltinRules
public import Init.Coe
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
public import Mathlib.Analysis.Calculus.ContDiff.Operations
open Real

@[expose] public section

/-! The physical dilation f(x) ↦ ell*f(x/ell), including actual spatial
derivatives and their genuine Banach-valued L² norms. -/

noncomputable section


open scoped ContDiff

namespace EulerPhysicalL2Scaling
open scoped ContDiff

open MeasureTheory EulerSmoothLimit EulerMeanHarmonic

variable {V : Type*} [NormedAddCommGroup V]

theorem lpNorm_sq_integral (f : Space → V) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume)^2 = ∫ x, ‖f x‖^2 := by
  rw [← (show ‖hf.toLp f‖ = lpNorm f 2 volume by rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]), EulerLpConvergence.norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem lpNorm_inv_dilation (f : Space → V) (hf : MemLp f 2 volume)
    ell (hell : 0 < ell) :
    lpNorm (fun x => f (ell⁻¹ • x)) 2 volume = sqrt (ell^3)*lpNorm f 2 volume := by
  have he := (show lpNorm (fun x => f (ell⁻¹ • x)) 2 volume ^ 2 = ell^3 * lpNorm f 2 volume ^ 2 by
      rw [lpNorm_sq_integral _ (memLp_dilation f hf ell⁻¹ (inv_ne_zero hell.ne')),
        lpNorm_sq_integral f hf]
      rw [Measure.integral_comp_inv_smul_of_nonneg volume (‖f ·‖^2) hell.le]
      simp [smul_eq_mul])
  have hs : (sqrt (ell^3))^2 = ell^3 := sq_sqrt (pow_nonneg hell.le 3)
  have hB := lpNorm_nonneg (f := fun x => f (ell⁻¹ • x)) (p := 2) (μ := volume)
  have hA : 0 ≤ sqrt (ell^3)*lpNorm f 2 volume :=
    mul_nonneg (sqrt_nonneg _) lpNorm_nonneg
  nlinarith [sq_nonneg (lpNorm f 2 volume)]

variable [NormedSpace ℝ V]

def scale (ell : ℝ) (f : Space → V) : Space → V := fun x => ell • f (ell⁻¹ • x)

theorem scale_contDiff ell (f : Space → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scale ell f) :=
  (hf.comp (contDiff_id.const_smul ell⁻¹)).const_smul ell

theorem iteratedFDeriv_scale ell (f : Space → V) (hf : ContDiff ℝ ∞ f)
    n x :
    iteratedFDeriv ℝ n (scale ell f) x =
      (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) := by
  have hc : ContDiff ℝ n (fun y => f (ell⁻¹ • y)) :=
    (hf.comp (contDiff_id.const_smul ell⁻¹)).of_le (by simp)
  change iteratedFDeriv ℝ n (fun y => ell • f (ell⁻¹ • y)) x = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    iteratedFDeriv_comp_const_smul ell⁻¹ (hf.of_le (by simp)), smul_smul]

theorem scale_jet_memLp ell (hell : 0 < ell) (f : Space → V) (hf : ContDiff ℝ ∞ f)
    n (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    MemLp (iteratedFDeriv ℝ n (scale ell f)) 2 volume := by
  rw [(funext (iteratedFDeriv_scale ell f hf n) : iteratedFDeriv ℝ n (scale ell f) =
      fun x => (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x))]
  exact (memLp_dilation _ hn ell⁻¹ (inv_ne_zero hell.ne')).const_smul (ell*(ell⁻¹)^n)

theorem lpNorm_scale_jet_le ell (hell : 0 < ell) (hell1 : ell ≤ 1)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) n
    (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume ≤
      (ell⁻¹)^n*lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
  rw [(show lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume =
   (ell*sqrt (ell^3)*(ell⁻¹)^n)*lpNorm (iteratedFDeriv ℝ n f) 2 volume by
      simp only [(funext (iteratedFDeriv_scale ell f hf n) : iteratedFDeriv ℝ n (scale ell f) = (ell*(ell⁻¹)^n) • (fun x => iteratedFDeriv ℝ n f (ell⁻¹ • x))), lpNorm_const_smul]
      change ‖ell*(ell⁻¹)^n‖*lpNorm (fun x => iteratedFDeriv ℝ n f (ell⁻¹ • x)) 2 volume = _
      rw [norm_eq_abs, abs_of_nonneg (mul_nonneg hell.le (pow_nonneg (inv_nonneg.2 hell.le) n)), lpNorm_inv_dilation _ hn ell hell]
      ring)]
  exact mul_le_mul_of_nonneg_right
    (by simpa [one_mul] using mul_le_mul_of_nonneg_right (show ell*sqrt (ell^3) ≤ 1 by exact (mul_le_mul hell1 ((sqrt_le_one).2 (pow_le_one₀ hell.le hell1 : ell^3 ≤ (1 : ℝ)) : sqrt (ell^3) ≤ 1) (sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)) (pow_nonneg (inv_nonneg.2 hell.le) n))
    lpNorm_nonneg

end EulerPhysicalL2Scaling
