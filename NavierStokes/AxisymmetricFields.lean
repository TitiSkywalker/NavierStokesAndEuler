module

public import NavierStokes.SpatialCurl
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth axisymmetric fields in Cartesian coordinates

Profiles use coordinates `(t,s,z)`, where `s=(x₀²+x₁²)/2`. The velocity is an
actual Euclidean curl. No division by the radius is used, including at the axis.
-/

noncomputable section

namespace NavierStokes.AxisymmetricFields

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

abbrev ProfilePoint := ℝ × (ℝ × ℝ)
abbrev Profile := ProfilePoint → ℝ

def projection (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem projection_apply i x : projection i x = x i := rfl

def radialEnergy (x : Space) : ℝ := (x 0 ^ 2 + x 1 ^ 2) / 2

def profilePoint (t : ℝ) (x : Space) : ProfilePoint := (t, (radialEnergy x, x 2))

def partialS (F : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ F p (0, (1, 0))
def partialZ (F : Profile) (p : ProfilePoint) : ℝ := fderiv ℝ F p (0, (0, 1))

def potential (H K : Profile) : VelocityField := fun w =>
  ((-(1 / 2) : ℝ) * (w.2 1 * H (profilePoint w.1 w.2))) • coordinateVector 0 +
  ((1 / 2 : ℝ) * (w.2 0 * H (profilePoint w.1 w.2))) • coordinateVector 1 +
  K (profilePoint w.1 w.2) • coordinateVector 2

def velocity (H K : Profile) : VelocityField := SpatialCurl.spatialCurl (potential H K)

theorem radialEnergy_nonneg x : 0 ≤ radialEnergy x := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

theorem contDiff_radialEnergy {n} : ContDiff ℝ n radialEnergy := (((projection 0).contDiff.pow 2).add
    ((projection 1).contDiff.pow 2)).div_const 2

theorem contDiff_profilePoint {n} :
    ContDiff ℝ n (fun w : SpaceTime => profilePoint w.1 w.2) :=
  contDiff_fst.prodMk ((contDiff_radialEnergy.comp contDiff_snd).prodMk
    ((projection 2).contDiff.comp contDiff_snd))

theorem contDiff_profilePoint_slice t {n} :
    ContDiff ℝ n (profilePoint t) :=
  contDiff_const.prodMk (contDiff_radialEnergy.prodMk (projection 2).contDiff)

def radialLinear (x : Space) : Space →L[ℝ] ℝ :=
  x 0 • projection 0 + x 1 • projection 1

def profileJacobian (x : Space) : Space →L[ℝ] ProfilePoint :=
  (0 : Space →L[ℝ] ℝ).prod ((radialLinear x).prod (projection 2))

@[simp] theorem profileJacobian_apply x v :
    profileJacobian x v = (0, (x 0 * v 0 + x 1 * v 1, v 2)) := by
  simp [profileJacobian, radialLinear]

def profileDerivative (F : Profile) (t : ℝ) (x : Space) : Space →L[ℝ] ℝ :=
  (fderiv ℝ F (profilePoint t x)).comp (profileJacobian x)

theorem hasFDerivAt_profile_composition (F : Profile) t x
    (hF : DifferentiableAt ℝ F (profilePoint t x)) :
    HasFDerivAt (fun y => F (profilePoint t y)) (profileDerivative F t x) x := hF.hasFDerivAt.comp x ((show HasFDerivAt (profilePoint t) (profileJacobian x) x by
      exact (hasFDerivAt_const t x).prodMk
        (((show HasFDerivAt radialEnergy (radialLinear x) x by
            have h0 := (projection 0).hasFDerivAt (x := x)
            have h1 := (projection 1).hasFDerivAt (x := x)
            convert! ((h0.fun_mul h0).fun_add (h1.fun_mul h1)).mul_const (1 / 2 : ℝ) using 1
            · grind [radialEnergy, projection_apply]
            · ext v
              simp [radialLinear]
              ring)).prodMk (projection 2).hasFDerivAt)))

theorem profileDerivative_apply F t x v :
    profileDerivative F t x v =
      (x 0 * v 0 + x 1 * v 1) * partialS F (profilePoint t x) +
        v 2 * partialZ F (profilePoint t x) := by
  unfold profileDerivative
  rw [ContinuousLinearMap.comp_apply, profileJacobian_apply]
  rw [(show (0, (x 0 * v 0 + x 1 * v 1, v 2)) =
      (x 0 * v 0 + x 1 * v 1) • ((0, (1, 0)) : ProfilePoint) +
        v 2 • ((0, (0, 1)) : ProfilePoint) by ext <;> simp), map_add, map_smul, map_smul]
  rfl

def potentialJacobian (H K : Profile) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  ((-(1 / 2) : ℝ) •
    (x 1 • profileDerivative H t x + H (profilePoint t x) • projection 1)).smulRight
      (coordinateVector 0) +
  ((1 / 2 : ℝ) •
    (x 0 • profileDerivative H t x + H (profilePoint t x) • projection 0)).smulRight
      (coordinateVector 1) +
  (profileDerivative K t x).smulRight (coordinateVector 2)

theorem hasFDerivAt_potential (H K : Profile) t x
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    HasFDerivAt (fun y => potential H K (t, y)) (potentialJacobian H K t x) x := by
  have hHv := hasFDerivAt_profile_composition H t x hH
  exact ((((projection 1).hasFDerivAt.mul hHv).const_mul (-(1 / 2))).smul_const
      (coordinateVector 0)).add
    (((((projection 0).hasFDerivAt.mul hHv).const_mul (1 / 2)).smul_const
      (coordinateVector 1))) |>.add ((hasFDerivAt_profile_composition K t x hK).smul_const (coordinateVector 2))

attribute [local simp] coordinateVector

attribute [local simp] profileDerivative_apply

attribute [local simp] potentialJacobian

theorem velocity_zero (H K : Profile) t x
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 0 =
      -x 0 * partialZ H (profilePoint t x) / 2 + x 1 * partialS K (profilePoint t x) := by
  change (SpatialCurl.curlLinear (fderiv ℝ (fun y => potential H K (t, y)) x)) 0 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, SpatialCurl.curlLinear_apply_zero]
  simp
  ring

theorem velocity_one (H K : Profile) t x
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 1 =
      -x 1 * partialZ H (profilePoint t x) / 2 - x 0 * partialS K (profilePoint t x) := by
  change (SpatialCurl.curlLinear (fderiv ℝ (fun y => potential H K (t, y)) x)) 1 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, SpatialCurl.curlLinear_apply_one]
  simp
  ring

theorem velocity_two (H K : Profile) t x
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) :
    velocity H K (t, x) 2 =
      H (profilePoint t x) + radialEnergy x * partialS H (profilePoint t x) := by
  change (SpatialCurl.curlLinear (fderiv ℝ (fun y => potential H K (t, y)) x)) 2 = _
  rw [(hasFDerivAt_potential H K t x hH hK).fderiv, SpatialCurl.curlLinear_apply_two]
  simp
  unfold radialEnergy
  ring

/-- Smoothness may be required only on a prescribed set of times. -/
theorem contDiffOn_potential {H K : Profile} {times} {n}
    (hH : ContDiffOn ℝ n H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ n K (times ×ˢ (univ : Set (ℝ × ℝ)))) :
    ContDiffOn ℝ n (potential H K) (times ×ˢ (univ : Set Space)) := by
  have hm : MapsTo (fun w => profilePoint w.1 w.2)
      (times ×ˢ (univ : Set Space)) (times ×ˢ (univ : Set (ℝ × ℝ))) := by
    intro w hw
    exact ⟨hw.1, mem_univ _⟩
  have hHv := hH.comp contDiff_profilePoint.contDiffOn hm
  exact (((contDiffOn_const.mul ((((projection 1).contDiff.comp contDiff_snd).contDiffOn : ContDiffOn ℝ n (fun w : SpaceTime => w.2 1) (times ×ˢ univ)).mul hHv)).smul contDiffOn_const).add
    ((contDiffOn_const.mul ((((projection 0).contDiff.comp contDiff_snd).contDiffOn : ContDiffOn ℝ n (fun w : SpaceTime => w.2 0) (times ×ˢ univ)).mul hHv)).smul contDiffOn_const)).add
    ((hK.comp contDiff_profilePoint.contDiffOn hm).smul contDiffOn_const)

theorem contDiffOn_velocity {H K : Profile} {times} {m n}
    (hH : ContDiffOn ℝ n H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ n K (times ×ˢ (univ : Set (ℝ × ℝ)))) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (velocity H K) (times ×ˢ (univ : Set Space)) :=
  SpatialCurl.contDiffOn_spatialCurl (contDiffOn_potential hH hK) hmn

theorem divergence_velocity_on {H K : Profile} {times}
    (hH : ContDiffOn ℝ 2 H (times ×ˢ (univ : Set (ℝ × ℝ))))
    (hK : ContDiffOn ℝ 2 K (times ×ˢ (univ : Set (ℝ × ℝ))))
    {t} (ht : t ∈ times) x : spatialDivergence (velocity H K) t x = 0 :=
  SpatialCurl.spatialDivergence_spatialCurl_on (contDiffOn_potential hH hK) ht x

/-- On the axis the field is purely axial with value `H(t,0,z)`, with no
limit or removable-singularity argument required. -/
theorem velocity_on_axis (H K : Profile) t x
    (hH : DifferentiableAt ℝ H (profilePoint t x))
    (hK : DifferentiableAt ℝ K (profilePoint t x)) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    velocity H K (t, x) = H (t, (0, x 2)) • coordinateVector 2 := by
  ext i
  fin_cases i
  · simp [velocity_zero H K t x hH hK, hx0, hx1, velocity_zero]
  · simp [velocity_one H K t x hH hK, hx0, hx1, velocity_one]
  · simp [velocity_two H K t x hH hK, profilePoint, radialEnergy, hx0, hx1, velocity_two]

/-- The Cartesian cylinder cut out by bounds on `s` and `z` is compact. -/
theorem isCompact_cylinder (R Z : ℝ) :
    IsCompact {x | radialEnergy x ≤ R ∧ |x 2| ≤ Z} := by
  apply (isCompact_closedBall (0 : Space) (Real.sqrt (2 * R + Z ^ 2))).of_isClosed_subset ((isClosed_le (contDiff_radialEnergy (n := 0)).continuous continuous_const).inter
      (isClosed_le (projection 2).continuous.abs continuous_const) : IsClosed {x | radialEnergy x ≤ R ∧ |x 2| ≤ Z})
  intro x hx
  have hz : (x 2) ^ 2 ≤ Z ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (x 2)) ((abs_nonneg (x 2)).trans hx.2 : 0 ≤ Z)).2 hx.2
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simpa [Real.norm_eq_abs, sq_abs] using (show (∑ i, (x i) ^ 2) ≤ 2 * R + Z ^ 2 by
      rw [Fin.sum_univ_three]
      have hr := hx.1
      dsimp [radialEnergy] at hr
      linarith)

end NavierStokes.AxisymmetricFields
