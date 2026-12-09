module

public import NavierStokes.AxisymmetricResidual
public import Aesop.BuiltinRules
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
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
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
open Finset

@[expose] public section

/-!
# Local Cartesian residual formulas for axisymmetric profiles

Only regularity at the evaluated profile point is required. The second
derivative formulas use equality of germs of first derivatives, so they do
not impose any condition on an unrelated profile point such as the axis.
-/

noncomputable section

namespace NavierStokes.LocalAxisymmetricResidual

open ProblemStatement Filter
open AxisymmetricFields (Profile ProfilePoint profilePoint partialS partialZ radialEnergy
  projection hasFDerivAt_profile_composition profileDerivative_apply contDiff_profilePoint_slice)
open AxisymmetricResidual
open scoped BigOperators ContDiff Topology

theorem contDiffAt_direction {g} {x} {m n}
    (hg : ContDiffAt ℝ n g x) (hmn : m + 1 ≤ n) i :
    ContDiffAt ℝ m (direction g i ·) x :=
  (hg.fderiv_right hmn).clm_apply contDiffAt_const

theorem direction_congr {a b} {x}
    (h : a =ᶠ[𝓝 x] b) i : direction a i x = direction b i x := by
  unfold direction
  rw [h.fderiv_eq]

theorem direction_add {a b} {x}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) i :
    direction (fun y => a y + b y) i x = direction a i x + direction b i x := by
  unfold direction
  rw [fderiv_fun_add ha hb]
  rfl

theorem direction_sub {a b} {x}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) i :
    direction (fun y => a y - b y) i x = direction a i x - direction b i x := by
  unfold direction
  rw [fderiv_fun_sub ha hb]
  rfl

theorem direction_coord_mul {g} {x}
    (hg : DifferentiableAt ℝ g x) i j :
    direction (fun y => y i * g y) j x =
      (coordinateVector j) i * g x + x i * direction g j x := by
  unfold direction
  change (fderiv ℝ (fun y => projection i y * g y) x) (coordinateVector j) = _
  rw [fderiv_fun_mul (projection i).differentiableAt hg]
  simp
  ring

theorem scalarLaplacian_coord_mul {g} {x}
    (hg : ContDiffAt ℝ 2 g x) i :
    scalarLaplacian (fun y => y i * g y) x =
      x i * scalarLaplacian g x + 2 * direction g i x := by
  unfold scalarLaplacian
  simp_rw [(fun {g : Space → ℝ} {x : Space}
      hg (i j : Fin 3) ↦ show direction (fun y => direction (fun z => z i * g z) j y) j x =
        2 * (coordinateVector j) i * direction g j x +
          x i * direction (direction g j ·) j x by
      have hd := hg.differentiableAt (by norm_num)
      have hdg := (contDiffAt_direction hg (m := 1) (by norm_num) j).differentiableAt (by norm_num)
      rw [direction_congr (show (fun y => direction (fun z => z i * g z) j y) =ᶠ[𝓝 x]
          (fun y => (coordinateVector j) i * g y + y i * direction g j y) by
          filter_upwards [hg.eventually (by norm_num)] with y hy
          exact direction_coord_mul (hy.differentiableAt (by norm_num)) i j) j]
      change (fderiv ℝ (fun y => (coordinateVector j) i * g y +
        projection i y * direction g j y) x) (coordinateVector j) = _
      rw [fderiv_fun_add (hd.const_mul ((coordinateVector j) i))
        ((projection i).differentiableAt.fun_mul hdg)]
      rw [fderiv_const_mul hd, fderiv_fun_mul (projection i).differentiableAt hdg]
      simp [direction]
      ring) hg]
  fin_cases i <;> simp [Fin.sum_univ_three, coordinateVector] <;> ring

theorem contDiffAt_lift {G : Profile} {t} {x} {n}
    (hG : ContDiffAt ℝ n G (profilePoint t x)) : ContDiffAt ℝ n (lift G t) x :=
  hG.comp x (contDiff_profilePoint_slice t).contDiffAt

theorem fderiv_lift_apply {G : Profile} {t} {x}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) v :
    fderiv ℝ (lift G t) x v =
      (x 0 * v 0 + x 1 * v 1) * partialS G (profilePoint t x) +
        v 2 * partialZ G (profilePoint t x) := by
  change (fderiv ℝ (fun y => G (profilePoint t y)) x) v = _
  rw [(hasFDerivAt_profile_composition G t x hG).fderiv]
  exact profileDerivative_apply G t x v

section

attribute [local simp] coordinateVector

theorem direction_lift_zero {G : Profile} {t} {x}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) :
    direction (lift G t) 0 x = x 0 * lift (partialS G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [lift]

theorem direction_lift_one {G : Profile} {t} {x}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) :
    direction (lift G t) 1 x = x 1 * lift (partialS G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [lift]

theorem direction_lift_two {G : Profile} {t} {x}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) :
    direction (lift G t) 2 x = lift (partialZ G) t x := by
  unfold direction
  rw [fderiv_lift_apply hG]
  simp [lift]

theorem scalarLaplacian_lift {G : Profile} {t} {x}
    (hG : ContDiffAt ℝ 2 G (profilePoint t x)) :
    scalarLaplacian (lift G t) x = laplaceScalar G (profilePoint t x) := by
  have hs : DifferentiableAt ℝ (partialS G) (profilePoint t x) :=
    (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hz : DifferentiableAt ℝ (partialZ G) (profilePoint t x) :=
    (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
  have hls : DifferentiableAt ℝ (lift (partialS G) t) x :=
    (hasFDerivAt_profile_composition (partialS G) t x hs).differentiableAt
  have hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (profilePoint t y) :=
    (contDiff_profilePoint_slice t (n := 0)).continuous.continuousAt
      (hG.eventually (by norm_num))
  unfold scalarLaplacian
  rw [Fin.sum_univ_three, direction_congr (show (direction (lift G t) 0 ·) =ᶠ[𝓝 x]
      (fun y => y 0 * lift (partialS G) t y) by
      filter_upwards [hA] with y hy
      exact direction_lift_zero (hy.differentiableAt (by norm_num))) 0, direction_congr (show (direction (lift G t) 1 ·) =ᶠ[𝓝 x]
      (fun y => y 1 * lift (partialS G) t y) by
      filter_upwards [hA] with y hy
      exact direction_lift_one (hy.differentiableAt (by norm_num))) 1, direction_congr (show (direction (lift G t) 2 ·) =ᶠ[𝓝 x] lift (partialZ G) t by
      filter_upwards [hA] with y hy
      exact direction_lift_two (hy.differentiableAt (by norm_num))) 2]
  rw [direction_coord_mul hls, direction_coord_mul hls, direction_lift_zero hs, direction_lift_one hs, direction_lift_two hz]
  simp [lift, laplaceScalar, profilePoint, radialEnergy]
  ring

end

theorem scalarLaplacian_weighted_zero {G : Profile} {t} {x}
    (hG : ContDiffAt ℝ 2 G (profilePoint t x)) :
    scalarLaplacian (fun y => y 0 * lift G t y) x =
      x 0 * laplaceWeighted G (profilePoint t x) := by
  rw [scalarLaplacian_coord_mul (contDiffAt_lift hG), scalarLaplacian_lift hG,
    direction_lift_zero (hG.differentiableAt (by norm_num))]
  unfold lift laplaceScalar laplaceWeighted
  ring

theorem scalarLaplacian_weighted_one {G : Profile} {t} {x}
    (hG : ContDiffAt ℝ 2 G (profilePoint t x)) :
    scalarLaplacian (fun y => y 1 * lift G t y) x =
      x 1 * laplaceWeighted G (profilePoint t x) := by
  rw [scalarLaplacian_coord_mul (contDiffAt_lift hG), scalarLaplacian_lift hG,
    direction_lift_one (hG.differentiableAt (by norm_num))]
  unfold lift laplaceScalar laplaceWeighted
  ring

/-- The spatial Jacobian uses derivatives only at the evaluated profile point. -/
theorem hasFDerivAt_velocity {B F U : Profile} {t} {x}
    (hB : DifferentiableAt ℝ B (profilePoint t x))
    (hF : DifferentiableAt ℝ F (profilePoint t x))
    (hU : DifferentiableAt ℝ U (profilePoint t x)) :
    HasFDerivAt (fun y => velocity B F U (t, y)) (velocityJacobian B F U t x) x := by
  have hb := hasFDerivAt_profile_composition B t x hB
  have hf := hasFDerivAt_profile_composition F t x hF
  exact hasFDerivAt_pack
    ((((projection 0).hasFDerivAt.mul hb).add ((projection 1).hasFDerivAt.mul hf)).neg)
    (((projection 0).hasFDerivAt.mul hf).sub ((projection 1).hasFDerivAt.mul hb)) (hasFDerivAt_profile_composition U t x hU)

attribute [local simp] pack

/-- The physical vector Laplacian is local in all three profiles. In
particular this applies to a radial quotient at any point where it is C². -/
theorem spatialLaplacian_velocity {B F U : Profile} {t} {x}
    (hB : ContDiffAt ℝ 2 B (profilePoint t x))
    (hF : ContDiffAt ℝ 2 F (profilePoint t x))
    (hU : ContDiffAt ℝ 2 U (profilePoint t x)) :
    spatialLaplacian (velocity B F U) t x =
      pack (-x 0 * laplaceWeighted B (profilePoint t x) -
        x 1 * laplaceWeighted F (profilePoint t x))
      (-x 1 * laplaceWeighted B (profilePoint t x) +
        x 0 * laplaceWeighted F (profilePoint t x))
      (laplaceScalar U (profilePoint t x)) := by
  have hb := contDiffAt_lift hB
  have hf := contDiffAt_lift hF
  have h0b : ContDiffAt ℝ 2 (fun y => y 0 * lift B t y) x :=
    (projection 0).contDiff.contDiffAt.mul hb
  have h1b : ContDiffAt ℝ 2 (fun y => y 1 * lift B t y) x :=
    (projection 1).contDiff.contDiffAt.mul hb
  have h0f : ContDiffAt ℝ 2 (fun y => y 0 * lift F t y) x :=
    (projection 0).contDiff.contDiffAt.mul hf
  have h1f : ContDiffAt ℝ 2 (fun y => y 1 * lift F t y) x :=
    (projection 1).contDiff.contDiffAt.mul hf
  have hx : ContDiffAt ℝ 2 (componentX B F t) x := (h0b.add h1f).neg
  have hy : ContDiffAt ℝ 2 (componentY B F t) x := h0f.sub h1b
  change vectorLaplacian (fun y => pack (componentX B F t y) (componentY B F t y)
    (lift U t y)) x = _
  rw [(fun {a b c : Space → ℝ} {x : Space}
      (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (hc : ContDiffAt ℝ 2 c x) ↦ show vectorLaplacian (fun y => pack (a y) (b y) (c y)) x =
        pack (scalarLaplacian a x) (scalarLaplacian b x) (scalarLaplacian c x) by
      unfold vectorLaplacian
      simp_rw [(fun i ↦ show fderiv ℝ (fun y => fderiv ℝ (fun z => pack (a z) (b z) (c z)) y
            (coordinateVector i)) x (coordinateVector i) =
          pack (direction (direction a i ·) i x)
            (direction (direction b i ·) i x)
            (direction (direction c i ·) i x) by
          rw [(show (fun y => fderiv ℝ (fun z => pack (a z) (b z) (c z)) y
              (coordinateVector i)) =ᶠ[𝓝 x]
              (fun y => pack (direction a i y) (direction b i y) (direction c i y)) by
              filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num),
                hc.eventually (by norm_num)] with y hay hby hcy
              exact fderiv_pack_apply (hay.differentiableAt (by norm_num))
                (hby.differentiableAt (by norm_num)) (hcy.differentiableAt (by norm_num))
                (coordinateVector i)).fderiv_eq]
          exact fderiv_pack_apply
            ((contDiffAt_direction ha (m := 1) (by norm_num) i).differentiableAt (by norm_num))
            ((contDiffAt_direction hb (m := 1) (by norm_num) i).differentiableAt (by norm_num))
            ((contDiffAt_direction hc (m := 1) (by norm_num) i).differentiableAt (by norm_num))
            (coordinateVector i))]
      simp [scalarLaplacian, pack, sum_add_distrib, ← sum_smul]) hx hy (contDiffAt_lift hU)]
  unfold componentX componentY
  rw [scalarLaplacian_neg, (fun {a b : Space → ℝ} {x : Space}
      (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) ↦ show scalarLaplacian (fun y => a y + b y) x = scalarLaplacian a x + scalarLaplacian b x by
      unfold scalarLaplacian
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [direction_congr (show (fun y => direction (fun z => a z + b z) i y) =ᶠ[𝓝 x]
          (fun y => direction a i y + direction b i y) by
          filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hay hby
          exact direction_add (hay.differentiableAt (by norm_num))
            (hby.differentiableAt (by norm_num)) i) i]
      exact direction_add
        ((contDiffAt_direction ha (m := 1) (by norm_num) i).differentiableAt (by norm_num))
        ((contDiffAt_direction hb (m := 1) (by norm_num) i).differentiableAt (by norm_num)) i) h0b h1f, (fun {a b : Space → ℝ} {x : Space}
      (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) ↦ show scalarLaplacian (fun y => a y - b y) x = scalarLaplacian a x - scalarLaplacian b x by
      unfold scalarLaplacian
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [direction_congr (show (fun y => direction (fun z => a z - b z) i y) =ᶠ[𝓝 x]
          (fun y => direction a i y - direction b i y) by
          filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hay hby
          exact direction_sub (hay.differentiableAt (by norm_num))
            (hby.differentiableAt (by norm_num)) i) i]
      exact direction_sub
        ((contDiffAt_direction ha (m := 1) (by norm_num) i).differentiableAt (by norm_num))
        ((contDiffAt_direction hb (m := 1) (by norm_num) i).differentiableAt (by norm_num)) i) h0f h1b]
  rw [scalarLaplacian_weighted_zero hB, scalarLaplacian_weighted_one hF,
    scalarLaplacian_weighted_zero hF, scalarLaplacian_weighted_one hB, scalarLaplacian_lift hU]
  ext i
  fin_cases i <;> simp [coordinateVector] <;> ring

theorem pressureGradient_pressure {P : Profile} {t} {x}
    (hP : DifferentiableAt ℝ P (profilePoint t x)) :
    pressureGradient (pressure P) t x =
      pack (x 0 * partialS P (profilePoint t x)) (x 1 * partialS P (profilePoint t x))
        (partialZ P (profilePoint t x)) := by
  change (∑ i, fderiv ℝ (lift P t) x (coordinateVector i) • coordinateVector i) = _
  simp_rw [fderiv_lift_apply hP]
  rw [Fin.sum_univ_three]
  simp [coordinateVector]

/-- Joint profile differentiability provides the time derivative at the
point, with no hypothesis about any other point of the spatial slice. -/
theorem hasFDerivAt_time_lift {G : Profile} {t} {x}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) :
    HasFDerivAt (lift G · x) (timeProfileDerivative G (profilePoint t x)) t := hG.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (radialEnergy x, x 2) t) : HasFDerivAt (profilePoint · x) timeProfileJacobian t)

section

attribute [local simp] coordinateVector

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- The exact physical residual at viscosity one, from regularity only at
the evaluated joint profile point. No `SliceC2` or `SliceDifferentiable`
hypothesis occurs. This does not assert that a radial quotient is smooth
at a point where its denominator vanishes. -/
theorem navierStokesResidual_velocity {B F U P : Profile} {t} {x}
    (hB : ContDiffAt ℝ 2 B (profilePoint t x))
    (hF : ContDiffAt ℝ 2 F (profilePoint t x))
    (hU : ContDiffAt ℝ 2 U (profilePoint t x))
    (hP : DifferentiableAt ℝ P (profilePoint t x)) :
    navierStokesResidual (velocity B F U) (pressure P) t x =
      pack (x 0 * residualRadial B F U P (profilePoint t x) +
        x 1 * residualAngular B F U (profilePoint t x))
      (x 1 * residualRadial B F U P (profilePoint t x) -
        x 0 * residualAngular B F U (profilePoint t x))
      (residualAxial B U P (profilePoint t x)) := by
  have hb := hB.differentiableAt (by norm_num)
  have hf := hF.differentiableAt (by norm_num)
  have hu := hU.differentiableAt (by norm_num)
  unfold navierStokesResidual
  rw [(fun {B F U : Profile} {t : ℝ} {x : Space}
      (hB : DifferentiableAt ℝ B (profilePoint t x))
      (hF : DifferentiableAt ℝ F (profilePoint t x))
      (hU : DifferentiableAt ℝ U (profilePoint t x)) ↦ show temporalDerivative (velocity B F U) t x =
        pack (-x 0 * partialT B (profilePoint t x) - x 1 * partialT F (profilePoint t x))
          (-x 1 * partialT B (profilePoint t x) + x 0 * partialT F (profilePoint t x))
          (partialT U (profilePoint t x)) by
      have hb := hasFDerivAt_time_lift hB
      have hf := hasFDerivAt_time_lift hF
      have hu := hasFDerivAt_time_lift hU
      change (fderiv ℝ (fun s => pack (-(x 0 * lift B s x + x 1 * lift F s x))
        (x 0 * lift F s x - x 1 * lift B s x) (lift U s x)) t) 1 = _
      rw [(hasFDerivAt_pack (((hb.const_mul (x 0)).fun_add (hf.const_mul (x 1))).fun_neg)
          ((hf.const_mul (x 0)).fun_sub (hb.const_mul (x 1))) hu).fderiv]
      simp
      ext i
      fin_cases i <;> simp <;> ring) hb hf hu, (fun {B F U : Profile} {t : ℝ} {x : Space}
      (hB : DifferentiableAt ℝ B (profilePoint t x))
      (hF : DifferentiableAt ℝ F (profilePoint t x))
      (hU : DifferentiableAt ℝ U (profilePoint t x)) ↦ show advection (velocity B F U) t x =
        pack (x 0 * advectionRadial B F U (profilePoint t x) +
          x 1 * advectionAngular B F U (profilePoint t x))
        (x 1 * advectionRadial B F U (profilePoint t x) -
          x 0 * advectionAngular B F U (profilePoint t x))
        (advectionAxial B U (profilePoint t x)) by
      change (fderiv ℝ (fun y => velocity B F U (t, y)) x) (velocity B F U (t, x)) = _
      rw [(hasFDerivAt_velocity hB hF hU).fderiv]
      simp [velocityJacobian, packDerivative_apply]
      ext i
      fin_cases i <;> simp [profileDerivative_apply, velocity, componentX, componentY, lift,
        advectionRadial, advectionAngular, advectionAxial, profilePoint, radialEnergy] <;> ring) hb hf hu,
    spatialLaplacian_velocity hB hF hU, pressureGradient_pressure hP]
  ext i
  fin_cases i <;> simp [
    residualRadial, residualAngular, residualAxial] <;> ring

end

end NavierStokes.LocalAxisymmetricResidual
