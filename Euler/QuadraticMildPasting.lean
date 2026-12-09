module

public import Euler.WindowSource
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics

@[expose] public section

/-! Exact continuation-by-pasting for the actual projected quadratic viscous equation. -/

noncomputable section

namespace EulerQuadraticMildPasting

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerVolterraConvolution
  EulerUniformHeatLocal EulerQuadraticSource EulerTimePathGluing EulerGainedMildPasting EulerWindowSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The local solver's actual quadratic Duhamel formula is exactly the literal zero-offset nonlinear source formula. -/
theorem quadratic_mild_window_iff {q} ν hν {S T} hT hTS
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    u₀ u :
    (∀ t, u t = quadraticDuhamel period ν hν hT hTS C u₀ u t) ↔
    (∀ t, u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
        (extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) (t.val-r))) := by
  have he (t : Icc (0 : ℝ) T) : quadraticDuhamel period ν hν hT hTS C u₀ u t =
      heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (extendPath T hT (windowSource C 0 T le_rfl (by simpa using hTS) u) (t.val-r)) := by
    unfold quadraticDuhamel
    apply congrArg (heatOperator period (q+1) (2*ν*t.val).toNNReal u₀+·)
    apply intervalIntegral.integral_congr
    intro r _
    exact congrArg (heatKernel period q ν hν r) (windowSource_zero C hT hTS u (t.val-r)).symm
  constructor <;> intro h t
  · exact (h t).trans (he t)
  · exact (h t).trans (he t).symm

/-- The actual projected quadratic mild equation is preserved when a genuine local restart is appended. -/
theorem glue_quadratic_mild {q} ν hν {S}
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    a b (ha : 0 ≤ a) (hb : 0 ≤ b) haS habS
    u
    (v : C(Icc (0 : ℝ) b, SobolevSpace period (q+1)))
    (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩) u₀
    (hsolu : ∀ t, u t = quadraticDuhamel period ν hν ha haS C u₀ u t)
    (hsolv : ∀ t, v t = heatOperator period (q+1) (2*ν*t.val).toNNReal (u ⟨a,ha,le_rfl⟩)+
      ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
        (C.apply (timeWindow a b ha habS (projIcc 0 b hb (t.val-r))) (v (projIcc 0 b hb (t.val-r))))) :
    ∀ t, gluePath a b ha hb u v hmatch t = quadraticDuhamel period ν hν (add_nonneg ha hb) habS C u₀
      (gluePath a b ha hb u v hmatch) t := by
  apply (quadratic_mild_window_iff period ν hν (add_nonneg ha hb) habS C u₀
    (gluePath a b ha hb u v hmatch)).2
  exact glue_gained_mild period ν hν a b ha hb u v hmatch
    (windowSource C 0 (a+b) le_rfl (by simpa using habS) (gluePath a b ha hb u v hmatch))
    (windowSource C 0 a le_rfl (by simpa using haS) u) (windowSource C a b ha habS v) u₀
    (windowSource_glue_left C a b ha hb habS u v hmatch)
    (windowSource_glue_right C a b ha hb habS u v hmatch)
    ((quadratic_mild_window_iff period ν hν ha haS C u₀ u).1 hsolu) hsolv

end EulerQuadraticMildPasting
