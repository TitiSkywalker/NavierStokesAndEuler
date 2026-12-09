module

public import Euler.EulerTimeRescaling
public import Euler.SmoothTimeFieldLinear
public import Euler.SmoothTimeFieldRestriction
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.Tactics
open SmoothTimeField

@[expose] public section

/-! Actual smooth coefficient paths and their true time derivatives under
the Euler amplitude/time scaling. The time interval is shortened by the
same positive amplitude used to normalize the initial velocity. -/

noncomputable section

namespace EulerTimeRescaling

open Set ContinuousLinearMap EulerVolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def coefficient (ε : ℝ) (hε : 0 < ε) (A : SmoothTimeField (Icc (0 : ℝ) 1) E V) :
    SmoothTimeField (Icc (0 : ℝ) ε) E V :=
  (A.compTime (timeMap ε hε)).map (ε⁻¹ • ContinuousLinearMap.id ℝ V)

def derivativeCoefficient (ε : ℝ) (hε : 0 < ε) (A : SmoothTimeField (Icc (0 : ℝ) 1) E V) :
    SmoothTimeField (Icc (0 : ℝ) ε) E V :=
  (A.compTime (timeMap ε hε)).map ((ε⁻¹)^2 • ContinuousLinearMap.id ℝ V)

theorem coefficient_time (ε : ℝ) hε
    (A A₁ : SmoothTimeField (Icc (0 : ℝ) 1) E V)
    (h : TimeDerivative 1 zero_le_one A A₁) :
    TimeDerivative ε hε.le (coefficient ε hε A) (derivativeCoefficient ε hε A₁) := by
  intro t x
  have hA : MapsTo (fun s => s/ε) (Icc (0 : ℝ) ε) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact ⟨div_nonneg hs.1 hε.le,(div_le_one hε).2 hs.2⟩
  have hd := ((h (timeMap ε hε t) x : HasDerivWithinAt (A.realField 1 zero_le_one · x)
      (A₁.field (timeMap ε hε t) x) (Icc (0 : ℝ) 1) ((t : ℝ)/ε)).scomp (t : ℝ) (show HasDerivWithinAt (fun r => r/ε) (1/ε) (Icc (0 : ℝ) ε) t by simpa only [id_eq] using ((hasDerivAt_id (t : ℝ)).div_const ε).hasDerivWithinAt) hA).const_smul ε⁻¹
  change HasDerivWithinAt
    (fun r => ε⁻¹ • A.realField 1 zero_le_one (r/ε) x)
    (ε⁻¹ • ((1/ε) • A₁.field (timeMap ε hε t) x)) (Icc (0 : ℝ) ε) t at hd
  simp only [one_div,smul_smul,← pow_two] at hd
  exact hd.congr_of_mem (fun r hr ↦ show (coefficient ε hε A).realField ε hε.le r x =
        ε⁻¹ • A.realField 1 zero_le_one (r/ε) x by
      simp only [coefficient,realField,extendPath,projIcc_of_mem hε.le hr,
        map_apply,smul_apply,id_apply,projIcc_of_mem zero_le_one (hA hr)]
      rfl) t.property

end EulerTimeRescaling
