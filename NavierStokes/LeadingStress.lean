module

public import NavierStokes.SlowDivergence
public import NavierStokes.SlowExpansionResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.ByCases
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
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import NavierStokes.ProfileHistories
public import NavierStokes.SimilarityProfile
open Real

@[expose] public section

/-!
# The leading stress and its genuine divergence

The lag variables in this file are the regular primitives constructed in
`ProfileHistories`. Every profile and physical derivative is a Fréchet
derivative. The physical identities keep the axial-viscosity remainder.
-/

noncomputable section

namespace NavierStokes.LeadingStress

open ProfileHistories
open SimilarityProfile (partialX partialEta pullback inner)
open CoordinateAlgebra (A L)
open scoped Topology ContDiff

variable {Ω : RadialDomain} (P : Profiles Ω)

/-- The angular source `S_q`; `Profiles.angularSource` is `H S_q`. -/
noncomputable def sourceTheta (h : ℝ) (w : Point) : ℝ :=
  P.angularSource h w / P.H w

/-- The axial source `S_n`. -/
noncomputable def sourceAxial (h : ℝ) (w : Point) : ℝ := P.axialSource h w

/-- The coefficient of the angular radial stress in Proposition 3.2. -/
noncomputable def theta (h : ℝ) (w : Point) : ℝ :=
  P.f w * w.1 * P.angularLag h w / L h w.2 + 2 * w.1 * partialX P.f w

/-- The coefficient of the axial radial stress in Proposition 3.2. -/
noncomputable def axial (h : ℝ) (w : Point) : ℝ :=
  sqrt (2 * w.1) * (partialX P.U w + P.axialLag h w / (2 * L h w.2))

noncomputable def slopeA (w : Point) : ℝ := -2 * w.1 * partialX P.f w / P.f w
noncomputable def slopeB (w : Point) : ℝ := 2 * w.1 * partialX P.U w / P.E w

theorem theta_eq_lag_minus_slope h {w} (hf : P.f w ≠ 0) :
    theta P h w = P.f w * (w.1 * P.angularLag h w / L h w.2 - slopeA P w) := by
  unfold theta slopeA
  field_simp ; ring

theorem axial_eq_lag_plus_slope h {w} (hX : 0 < w.1)
    (hf : P.f w ≠ 0) :
    axial P h w = P.f w *
      (w.1 * P.axialLag h w / (L h w.2 * P.E w) + slopeB P w) := by
  have hr : sqrt (2 * w.1) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
  have hr2 : sqrt (2 * w.1) ^ 2 = 2 * w.1 := sq_sqrt (by positivity)
  unfold axial slopeB Profiles.E
  generalize hA : sqrt (2 * w.1) = r at *
  by_cases hL : L h w.2 = 0
  · grind [mul_zero, zero_mul, div_zero, zero_add]
  · grind

theorem partialX_hasDerivAt {f : Field} {w} (hf : DifferentiableAt ℝ f w) :
    HasDerivAt (fun x => f (x, w.2)) (partialX f w) w.1 := hf.hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))

theorem partialX_H {w} (hw : w ∈ Ω.carrier) :
    partialX P.H w = 2 * P.f w + 2 * w.1 * partialX P.f w := ((partialX_hasDerivAt (P.H_smooth.differentiableOn (by simp) w hw
      |>.differentiableAt (Ω.isOpen.mem_nhds hw))).unique (((hasDerivAt_id w.1).const_mul 2).mul (partialX_hasDerivAt (P.f_smooth.differentiableOn (by simp) w hw
          |>.differentiableAt (Ω.isOpen.mem_nhds hw))))).trans (by simp)

theorem theta_smoothAt h {w} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hf : P.f w ≠ 0) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (theta P h) w := (((((P.f_smooth.contDiffAt (Ω.isOpen.mem_nhds hw)).mul contDiffAt_fst).mul (P.angularLag_smoothAt h hw hX (P.H_ne_zero hX hf))).div (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2)) : ContDiffAt ℝ ∞ (fun v : Point => L h v.2) w) hL).add
    ((contDiffAt_const.mul contDiffAt_fst).mul ((radialPartial_smooth Ω P.f_smooth).contDiffAt (Ω.isOpen.mem_nhds hw) : ContDiffAt ℝ ∞ (partialX P.f) w)))

theorem axial_smoothAt h {w} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (axial P h) w := ((contDiffAt_const.mul contDiffAt_fst).sqrt (mul_ne_zero (by norm_num) hX)).mul
    (((radialPartial_smooth Ω P.U_smooth).contDiffAt (Ω.isOpen.mem_nhds hw) : ContDiffAt ℝ ∞ (partialX P.U) w).add ((P.axialLag_smoothAt h hw hX).div (contDiffAt_const.mul (contDiffAt_const.sub
        (contDiffAt_const.mul (contDiffAt_snd.pow 2))) : ContDiffAt ℝ ∞ (fun v : Point => 2 * L h v.2) w) (mul_ne_zero (by norm_num) hL)))

/-- The coefficient of the angular inviscid residual is the negative lag source. -/
theorem theta_transport_coefficient h {w} (hw : w ∈ Ω.carrier)
    (hX : w.1 ≠ 0) (hf : P.f w ≠ 0) (hL : L h w.2 ≠ 0) :
    SimilarityProfile.T h (-A h - 1 / 2) P.f w +
        SlowDivergence.radialFlux h 0 P.U w * (partialX P.f w + P.f w / w.1) +
        P.U w * SimilarityProfile.Z h (-A h - 1 / 2) P.f w =
      -P.f w * sourceTheta P h w / L h w.2 := by
  have hHx : radialPartial P.H w = 2 * P.f w + 2 * w.1 * partialX P.f w :=
    partialX_H P hw
  unfold sourceTheta Profiles.angularSource StressAlgebra.angularSource
  rw [hHx, P.parameterPartial_H hw, P.W_formula h hw]
  dsimp [SimilarityProfile.T, SimilarityProfile.Z, CoordinateAlgebra.timeCoeff,
    CoordinateAlgebra.axialCoeff, SlowDivergence.radialFlux, Profiles.H, Profiles.Ubar,
    A, CoordinateAlgebra.D, StressAlgebra.axialExponent,
    StressAlgebra.coordinateFactor, CoordinateAlgebra.d, partialEta,
    radialPartial, parameterPartial]
  field_simp ; ring

/-- The axial inviscid residual includes the actual derivative of the constructed pressure. -/
theorem axial_transport_coefficient h {w} (hw : w ∈ Ω.carrier)
    (hL : L h w.2 ≠ 0) :
    SimilarityProfile.T h (-A h) P.U w +
        SlowDivergence.radialFlux h 0 P.U w * partialX P.U w +
        P.U w * SimilarityProfile.Z h (-A h) P.U w +
        SimilarityProfile.Z h (-2 * A h) P.pressure w =
      -sourceAxial P h w / L h w.2 := by
  have hπ : partialX P.pressure w = P.f w ^ 2 := P.radialPartial_pressure hw
  unfold sourceAxial Profiles.axialSource StressAlgebra.axialSource
  dsimp [SimilarityProfile.T, SimilarityProfile.Z, CoordinateAlgebra.timeCoeff,
    CoordinateAlgebra.axialCoeff]
  rw [hπ, P.W_formula h hw]
  dsimp [SlowDivergence.radialFlux, Profiles.Ubar, A, CoordinateAlgebra.D,
    StressAlgebra.axialExponent, StressAlgebra.velocityExponent, StressAlgebra.coordinateFactor,
    CoordinateAlgebra.d, partialX, partialEta, radialPartial, parameterPartial]
  field_simp ; ring

/-- Cylindrical radial divergence `(∂r + k/r)S`, in the regular coordinate `s=r²/2`. -/
noncomputable def radialDivergence (k : ℝ) (S : SimilarityProfile.PhysicalProfile)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  sqrt (2 * p.2.1) * SimilarityProfile.partialS S p +
    k * S p / sqrt (2 * p.2.1)

theorem physical_radius {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) :
    sqrt (2 * p.2.1) = SimilarityProfile.q h p ^ (1 / (2 : ℝ)) *
      sqrt (2 * (inner h p).1) := by
  rw [← SlowExpansionResidual.q_mul_X hh hh1 hp,
    show 2 * (SimilarityProfile.q h p * (inner h p).1) =
      SimilarityProfile.q h p * (2 * (inner h p).1) by ring,
    sqrt_mul (SimilarityProfile.q_pos hh hh1 hp).le, sqrt_eq_rpow]

/-- The physical stress scaling produces exactly the cylindrical profile divergence. -/
theorem radialDivergence_pullback {h b} (hh : 0 < h) (hh1 : h < 1 / 2)
    k {S : Field} {p} (hp : p.1 < 1)
    (hS : DifferentiableAt ℝ S (inner h p)) :
    radialDivergence k (pullback h b S) p = SimilarityProfile.q h p ^ (b - 1 / 2) *
      (sqrt (2 * (inner h p).1) * partialX S (inner h p) +
        k * S (inner h p) / sqrt (2 * (inner h p).1)) := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  unfold radialDivergence
  rw [SimilarityProfile.partialS_pullback hh hh1 hp hS, physical_radius hh hh1 hp]
  unfold pullback
  calc
    _ = (SimilarityProfile.q h p ^ (1 / (2 : ℝ)) * SimilarityProfile.q h p ^ (b - 1)) *
        (sqrt (2 * (inner h p).1) * partialX S (inner h p)) +
        (SimilarityProfile.q h p ^ b / SimilarityProfile.q h p ^ (1 / (2 : ℝ))) *
          (k * S (inner h p) / sqrt (2 * (inner h p).1)) := by ring
    _ = _ := by rw [(show SimilarityProfile.q h p ^ (1 / (2 : ℝ)) *
      SimilarityProfile.q h p ^ (b - 1) = SimilarityProfile.q h p ^ (b - 1 / 2) by
        rw [← rpow_add hq]
        congr 1
        ring), ((rpow_sub hq _ _).symm : SimilarityProfile.q h p ^ b / SimilarityProfile.q h p ^ (1 / (2 : ℝ)) =
      SimilarityProfile.q h p ^ (b - 1 / 2))]; ring

theorem radius_mul_rpow {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    (b : ℝ) {p} (hp : p.1 < 1) :
    sqrt (2 * p.2.1) * SimilarityProfile.q h p ^ b =
      SimilarityProfile.q h p ^ (b + 1 / 2) * sqrt (2 * (inner h p).1) := by
  rw [physical_radius hh hh1 hp]
  calc
    _ = (SimilarityProfile.q h p ^ (1 / (2 : ℝ)) * SimilarityProfile.q h p ^ b) *
        sqrt (2 * (inner h p).1) := by ring
    _ = _ := by rw [← rpow_add (SimilarityProfile.q_pos hh hh1 hp), add_comm]

theorem inner_X_pos {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p} (hp : p.1 < 1) (hs : 0 < p.2.1) :
    0 < (inner h p).1 := div_pos hs (SimilarityProfile.q_pos hh hh1 hp)

end NavierStokes.LeadingStress
