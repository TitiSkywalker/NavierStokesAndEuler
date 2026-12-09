module

public import NavierStokes.LocalAxisymmetricResidual
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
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
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
open Real

@[expose] public section

/-!
# Actual Cartesian differential operators in cylindrical coordinates

The chart is `(r,theta,z) ↦ (r cos theta,r sin theta,z)`.  Coordinate
derivatives are actual Fréchet derivatives. Pulling Cartesian fields back
through this chart avoids choosing a global inverse angular coordinate.
-/

namespace NavierStokes.CylindricalResidual

noncomputable section

open ProblemStatement Filter
open AxisymmetricFields (projection)
open AxisymmetricResidual (pack pack_zero pack_one pack_two packDerivative
  packDerivative_apply hasFDerivAt_pack)
open scoped BigOperators ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The three arguments are `r`, `theta`, and `z`, respectively. -/
noncomputable def chart (q : Space) : Space :=
  pack (q 0 * cos (q 1)) (q 0 * sin (q 1)) (q 2)

noncomputable def horizontal : Space →L[ℝ] Space :=
  packDerivative (projection 0) (projection 1) 0

/-- Infinitesimal rotation: `(a,b,c) ↦ (-b,a,0)`. -/
noncomputable def connection : Space →L[ℝ] Space :=
  packDerivative (-(projection 1)) (projection 0) 0

noncomputable def vertical : Space →L[ℝ] Space :=
  packDerivative 0 0 (projection 2)

noncomputable def frame (θ : ℝ) : Space →L[ℝ] Space :=
  cos θ • horizontal + sin θ • connection + vertical

attribute [local simp] coordinateVector

attribute [local simp] connection

theorem frame_apply θ v :
    frame θ v = pack (cos θ * v 0 - sin θ * v 1)
      (sin θ * v 0 + cos θ * v 1) (v 2) := by
  ext i
  fin_cases i <;> simp [frame, horizontal, vertical, pack] <;> ring

attribute [local simp] packDerivative_apply

theorem connection_apply v : connection v = pack (-v 1) (v 0) 0 := by
  simp

theorem frame_inverse θ v : frame (-θ) (frame θ v) = v := by
  ext i
  fin_cases i
  · simp [frame_apply, cos_neg, sin_neg]
    linear_combination (v 0) * cos_sq_add_sin_sq θ
  · simp [frame_apply, cos_neg, sin_neg]
    linear_combination (v 1) * cos_sq_add_sin_sq θ
  · simp [frame_apply]

theorem frame_inverse' θ v : frame θ (frame (-θ) v) = v := by grind [neg_neg, frame_inverse]

noncomputable def chartJacobian (q : Space) : Space →L[ℝ] Space :=
  (frame (q 1)).comp (packDerivative (projection 0) (q 0 • projection 1) (projection 2))

theorem chartJacobian_apply q v :
    chartJacobian q v = frame (q 1) (pack (v 0) (q 0 * v 1) (v 2)) := by aesop

attribute [local simp] chartJacobian_apply

theorem hasFDerivAt_chart q : HasFDerivAt chart (chartJacobian q) q := by
  have h0 := (projection 0).hasFDerivAt (x := q)
  have h1 := (projection 1).hasFDerivAt (x := q)
  convert! hasFDerivAt_pack (h0.mul h1.cos) (h0.mul h1.sin) ((projection 2).hasFDerivAt (x := q)) using 1
  ext v i
  fin_cases i <;> simp [frame_apply] <;> ring

theorem contDiff_chart {n} : ContDiff ℝ n chart := by
  unfold chart pack
  exact ((((projection 0).contDiff.mul (projection 1).contDiff.cos).smul contDiff_const).add
    (((projection 0).contDiff.mul (projection 1).contDiff.sin).smul contDiff_const)).add
    ((projection 2).contDiff.smul contDiff_const)

noncomputable def dCoord (i : Fin 3) (f : Space → E) (q : Space) : E :=
  fderiv ℝ f q (coordinateVector i)

noncomputable def euclideanLaplacian (f : Space → E) (x : Space) : E :=
  ∑ i, dCoord i (dCoord i f) x

noncomputable def scalarLaplacian (f : Space → E) (q : Space) : E :=
  dCoord 0 (dCoord 0 f) q + (q 0)⁻¹ • dCoord 0 f q +
    ((q 0) ^ 2)⁻¹ • dCoord 1 (dCoord 1 f) q + dCoord 2 (dCoord 2 f) q

theorem contDiffAt_dCoord {f : Space → E} {q} {m n}
    (hf : ContDiffAt ℝ n f q) (hmn : m + 1 ≤ n) i :
    ContDiffAt ℝ m (dCoord i f) q :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

theorem dCoord_congr {f g : Space → E} {q}
    (h : f =ᶠ[𝓝 q] g) i : dCoord i f q = dCoord i g q := by
  unfold dCoord
  rw [h.fderiv_eq]

theorem dCoord_add {f g : Space → E} {q}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) i :
    dCoord i (fun y => f y + g y) q = dCoord i f q + dCoord i g q := by
  unfold dCoord
  rw [fderiv_fun_add hf hg]
  rfl

theorem dCoord_map (L : E →L[ℝ] F) {f} {q}
    (hf : DifferentiableAt ℝ f q) i :
    dCoord i (fun y => L (f y)) q = L (dCoord i f q) := by
  unfold dCoord
  change (fderiv ℝ (L ∘ f) q) _ = _
  simp only [(L.hasFDerivAt.comp q hf.hasFDerivAt).fderiv]
  rfl

theorem fderiv_pullback {f : Space → E} {q}
    (hf : DifferentiableAt ℝ f (chart q)) v :
    fderiv ℝ (fun y => f (chart y)) q v = fderiv ℝ f (chart q) (chartJacobian q v) := by
  change (fderiv ℝ (f ∘ chart) q) _ = _
  simp only [(hf.hasFDerivAt.comp q (hasFDerivAt_chart q)).fderiv]
  rfl

/-- Resolve a Cartesian vector into chart-coordinate components. -/
noncomputable def chartVector (q v : Space) : Space :=
  let w := frame (-(q 1)) v
  pack (w 0) (w 1 / q 0) (w 2)

/-- Exact first-order bridge from ordinary Cartesian derivatives. -/
theorem cartesian_derivative_from_pullback {f : Space → E} {q}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) v :
    fderiv ℝ f (chart q) v =
      fderiv ℝ (fun y => f (chart y)) q (chartVector q v) := by
  rw [fderiv_pullback hf, (show chartJacobian q (chartVector q v) = v by
      rw [chartJacobian_apply]
      rw [(show pack ((chartVector q v) 0) (q 0 * (chartVector q v) 1)
          ((chartVector q v) 2) = frame (-(q 1)) v by
          ext i
          fin_cases i <;> simp [chartVector, hr, mul_div_cancel₀]), frame_inverse'])]

/-- The actual second Fréchet derivative, with the two directions displayed. -/
noncomputable def hessian (f : Space → E) (x v w : Space) : E :=
  fderiv ℝ (fderiv ℝ f) x v w

attribute [local simp] dCoord

theorem second_chain {f : Space → E} {g} {q}
    (hf : ContDiffAt ℝ 2 f (g q)) (hg : ContDiffAt ℝ 2 g q) i :
    dCoord i (dCoord i (f ∘ g)) q =
      hessian f (g q) (dCoord i g q) (dCoord i g q) +
        fderiv ℝ f (g q) (dCoord i (dCoord i g) q) := by
  rw [dCoord_congr (show dCoord i (f ∘ g) =ᶠ[𝓝 q]
      fun y => fderiv ℝ f (g y) (dCoord i g y) by
      have hA : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ 2 f (g y) :=
        hg.continuousAt (hf.eventually (by norm_num))
      filter_upwards [hA, hg.eventually (by norm_num)] with y hyf hyg
      exact congrArg (fun L => L (coordinateVector i))
        ((hyf.differentiableAt (by norm_num)).hasFDerivAt.comp y
          (hyg.differentiableAt (by norm_num)).hasFDerivAt).fderiv)]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgD := hg.differentiableAt (by norm_num)
  change (fderiv ℝ (fun y => ((fderiv ℝ f) ∘ g) y (dCoord i g y)) q)
    (coordinateVector i) = _
  rw [fderiv_clm_apply (hD.comp q hgD) ((contDiffAt_dCoord hg (m := 1) (by norm_num) i).differentiableAt (by norm_num))]
  rw [show fderiv ℝ ((fderiv ℝ f) ∘ g) q =
      (fderiv ℝ (fderiv ℝ f) (g q)).comp (fderiv ℝ g q) from
    (hD.hasFDerivAt.comp q hgD.hasFDerivAt).fderiv]
  simp [hessian, add_comm]

theorem dCoord_chart_zero q :
    dCoord 0 chart q = pack (cos (q 1)) (sin (q 1)) 0 := by
  simp [(hasFDerivAt_chart q).fderiv, frame_apply]

theorem dCoord_chart_one q :
    dCoord 1 chart q = pack (-(q 0) * sin (q 1)) (q 0 * cos (q 1)) 0 := by
  simp [(hasFDerivAt_chart q).fderiv, frame_apply]
  ring_nf

theorem dCoord_chart_two q : dCoord 2 chart q = coordinateVector 2 := by
  simp [(hasFDerivAt_chart q).fderiv, frame_apply, pack]

theorem dCoord_pullback {f : Space → E} {q}
    (hf : DifferentiableAt ℝ f (chart q)) i :
    dCoord i (f ∘ chart) q =
      fderiv ℝ f (chart q) (dCoord i chart q) := by grind [dCoord, Function.comp_def, (hasFDerivAt_chart q).fderiv, fderiv_pullback]

/-- The cylindrical scalar Laplacian is the pullback of the Cartesian trace. -/
theorem scalarLaplacian_pullback {f : Space → E} {q}
    (hf : ContDiffAt ℝ 2 f (chart q)) (hr : q 0 ≠ 0) :
    scalarLaplacian (fun y => f (chart y)) q = euclideanLaplacian f (chart q) := by
  have hc : ContDiffAt ℝ 2 chart q := contDiff_chart.contDiffAt
  change scalarLaplacian (f ∘ chart) q = _
  unfold scalarLaplacian euclideanLaplacian
  rw [second_chain hf hc 0, second_chain hf hc 1, second_chain hf hc 2,
    dCoord_pullback (hf.differentiableAt (by norm_num)) 0,
    (fun q ↦ show dCoord 0 (dCoord 0 chart) q = 0 by
        rw [show dCoord 0 chart = fun y => pack (cos (y 1)) (sin (y 1)) 0 from
          funext dCoord_chart_zero]
        have h1 : HasFDerivAt (fun y => y 1) (projection 1) q :=
          (projection 1).hasFDerivAt
        have hz : HasFDerivAt (fun _ => (0 : ℝ)) 0 q := hasFDerivAt_const (𝕜 := ℝ) 0 q
        unfold dCoord
        rw [(hasFDerivAt_pack h1.cos h1.sin hz).fderiv]
        simp [pack]), (fun q ↦ show dCoord 1 (dCoord 1 chart) q = -(q 0) • dCoord 0 chart q by
        rw [show dCoord 1 chart = fun y =>
            pack (-(y 0) * sin (y 1)) (y 0 * cos (y 1)) 0 from
          funext dCoord_chart_one]
        have h0 : HasFDerivAt (fun y => y 0) (projection 0) q :=
          (projection 0).hasFDerivAt
        have h1 : HasFDerivAt (fun y => y 1) (projection 1) q :=
          (projection 1).hasFDerivAt
        change (fderiv ℝ (fun y => pack (-y 0 * sin (y 1))
          (y 0 * cos (y 1)) 0) q) _ = _
        simp only [(hasFDerivAt_pack (h0.fun_neg.fun_mul h1.sin) (h0.fun_mul h1.cos) (hasFDerivAt_const (𝕜 := ℝ) 0 q : HasFDerivAt (fun _ => (0 : ℝ)) 0 q)).fderiv, dCoord_chart_zero]
        ext i
        fin_cases i <;> simp), (fun q ↦ show dCoord 2 (dCoord 2 chart) q = 0 by
        rw [show dCoord 2 chart = fun _ => coordinateVector 2 from funext dCoord_chart_two]
        simp)]
  simp only [Fin.sum_univ_three, (fun {f : Space → E} {q : Space}
      hf i ↦ show dCoord i (dCoord i f) q = hessian f q (coordinateVector i) (coordinateVector i) by
      unfold dCoord hessian
      rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) : DifferentiableAt ℝ (fderiv ℝ f) q) (differentiableAt_const _)]
      simp) hf, dCoord_chart_zero,
    dCoord_chart_one, dCoord_chart_two, hessian, pack, map_add, map_smul,
    map_zero, _root_.add_apply, _root_.smul_apply,
    zero_smul, add_zero]
  match_scalars <;> field_simp [hr] <;> linarith [cos_sq_add_sin_sq (q 1)]

theorem contDiff_frame {n} : ContDiff ℝ n frame := by
  unfold frame
  exact ((contDiff_id.cos.smul contDiff_const).add
    (contDiff_id.sin.smul contDiff_const)).add contDiff_const

/-- Cartesian representation of cylindrical vector components. -/
noncomputable def encode (w : Space → Space) (q : Space) : Space := frame (q 1) (w q)

theorem fderiv_encode {w} {q}
    (hw : DifferentiableAt ℝ w q) v :
    fderiv ℝ (encode w) q v =
      frame (q 1) (fderiv ℝ w q v + v 1 • connection (w q)) := by
  unfold encode
  rw [(((show HasFDerivAt (fun y => frame (y 1))
   ((projection 1).smulRight ((frame (q 1)).comp connection)) q by
      have h1 : HasFDerivAt (fun y => y 1) (projection 1) q :=
        (projection 1).hasFDerivAt
      convert! ((h1.cos.smul_const horizontal).add (h1.sin.smul_const connection)).add_const
        vertical using 1
      ext v w i
      fin_cases i <;> simp [ frame_apply, horizontal, pack] <;> ring)).clm_apply hw.hasFDerivAt).fderiv]
  simp [map_add, map_smul]

theorem dCoord_encode {w} {q}
    (hw : DifferentiableAt ℝ w q) i :
    dCoord i (encode w) q =
      frame (q 1) (dCoord i w q + (coordinateVector i) 1 • connection (w q)) :=
  fderiv_encode hw (coordinateVector i)

theorem dCoord_const_smul {f : Space → E} {q}
    (hf : DifferentiableAt ℝ f q) (a : ℝ) i :
    dCoord i (a • f ·) q = a • dCoord i f q := by
  unfold dCoord
  rw [fderiv_fun_const_smul hf a]
  rfl

theorem dCoord_dCoord_encode {w} {q}
    (hw : ContDiffAt ℝ 2 w q) i :
    dCoord i (dCoord i (encode w)) q = frame (q 1)
      (dCoord i (dCoord i w) q +
        (2 * (coordinateVector i) 1) • connection (dCoord i w q) +
        ((coordinateVector i) 1) ^ 2 • connection (connection (w q))) := by
  have hwD := hw.differentiableAt (by norm_num)
  have hDi := (contDiffAt_dCoord hw (m := 1) (by norm_num) i).differentiableAt (by norm_num)
  have hJ : DifferentiableAt ℝ (fun y => connection (w y)) q :=
    connection.differentiableAt.comp q hwD
  rw [dCoord_congr (show dCoord i (encode w) =ᶠ[𝓝 q]
      encode (fun y => dCoord i w y + (coordinateVector i) 1 • connection (w y)) by
      filter_upwards [hw.eventually (by norm_num)] with y hy
      exact dCoord_encode (hy.differentiableAt (by norm_num)) i) i,
    dCoord_encode (hDi.fun_add (hJ.fun_const_smul _)) i,
    dCoord_add hDi (hJ.fun_const_smul _) i,
    dCoord_const_smul hJ _ i, dCoord_map connection hwD i]
  congr 1
  simp only [map_add, map_smul]
  module

/-- Vector Laplacian of physical components in the moving cylindrical basis. -/
noncomputable def vectorLaplacian (w : Space → Space) (q : Space) : Space :=
  scalarLaplacian w q + (2 / (q 0) ^ 2) • connection (dCoord 1 w q) +
    ((q 0) ^ 2)⁻¹ • connection (connection (w q))

/-- Cylindrical components of an arbitrary Cartesian vector field. -/
noncomputable def components (f : Space → Space) (q : Space) : Space :=
  frame (-(q 1)) (f (chart q))

theorem encode_components f :
    encode (components f) = fun q => f (chart q) := by
  funext q
  exact frame_inverse' (q 1) (f (chart q))

theorem differentiableAt_components {f} {q}
    (hf : DifferentiableAt ℝ f (chart q)) : DifferentiableAt ℝ (components f) q :=
  (((contDiff_frame (n := 1)).differentiable (by norm_num) _).comp q
    (projection 1).differentiableAt.neg).clm_apply
      (hf.comp q (hasFDerivAt_chart q).differentiableAt)

theorem contDiffAt_components {f} {q} {n}
    (hf : ContDiffAt ℝ n f (chart q)) : ContDiffAt ℝ n (components f) q :=
  (contDiff_frame.contDiffAt.comp q (projection 1).contDiff.contDiffAt.neg).clm_apply
    (hf.comp q contDiff_chart.contDiffAt)

theorem fderiv_pack (f : Space → E) q a b c :
    fderiv ℝ f q (pack a b c) =
      a • dCoord 0 f q + b • dCoord 1 f q + c • dCoord 2 f q := by
  simp [pack]

/-- Cartesian directional differentiation, resolved in the cylindrical frame. -/
theorem cartesianDerivative_components {f} {q}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) b :
    frame (-(q 1)) (fderiv ℝ f (chart q) (frame (q 1) b)) =
      b 0 • dCoord 0 (components f) q +
        (b 1 / q 0) • (dCoord 1 (components f) q + connection (components f q)) +
        b 2 • dCoord 2 (components f) q := by
  rw [cartesian_derivative_from_pullback hf hr, ← encode_components,
    fderiv_encode (differentiableAt_components hf), frame_inverse]
  simp [chartVector, frame_inverse, fderiv_pack, pack_one]
  module

noncomputable def vectorAdvection (w : Space → Space) (q : Space) : Space :=
  w q 0 • dCoord 0 w q + (w q 1 / q 0) • (dCoord 1 w q + connection (w q)) +
    w q 2 • dCoord 2 w q

noncomputable def euclideanDivergence (f : Space → Space) (x : Space) : ℝ :=
  ∑ i, (fderiv ℝ f x (coordinateVector i)) i

noncomputable def vectorDivergence (w : Space → Space) (q : Space) : ℝ :=
  (dCoord 0 w q) 0 + w q 0 / q 0 + (dCoord 1 w q) 1 / q 0 + (dCoord 2 w q) 2

attribute [local simp] Fin.sum_univ_three

theorem cartesianDivergence_components {f} {q}
    (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) :
    euclideanDivergence f (chart q) = vectorDivergence (components f) q := by
  unfold euclideanDivergence
  rw [(fun (A : Space →L[ℝ] Space) θ ↦ show (∑ i, (A (coordinateVector i)) i) =
        ∑ i, (frame (-θ) (A (frame θ (coordinateVector i)))) i by
      simp [frame_apply, pack]
      linear_combination -((A (EuclideanSpace.single 0 1)) 0 +
        (A (EuclideanSpace.single 1 1)) 1) * cos_sq_add_sin_sq θ) _ (q 1)]
  simp_rw [cartesianDerivative_components hf hr]
  simp [vectorDivergence, connection_apply]
  ring

noncomputable def euclideanGradient (f : Space → ℝ) (x : Space) : Space :=
  ∑ i, dCoord i f x • coordinateVector i

noncomputable def scalarGradient (f : Space → ℝ) (q : Space) : Space :=
  pack (dCoord 0 f q) (dCoord 1 f q / q 0) (dCoord 2 f q)

/-- Pullback of a time-dependent velocity into the moving cylindrical frame. -/
noncomputable def velocityComponents (u : VelocityField) : VelocityField :=
  fun tq => components (fun x => u (tq.1, x)) tq.2

noncomputable def pressurePullback (p : PressureField) : PressureField :=
  fun tq => p (tq.1, chart tq.2)

noncomputable def cylindricalResidual (w : VelocityField) (p : PressureField)
    (t : ℝ) (q : Space) : Space :=
  temporalDerivative w t q + vectorAdvection (fun y => w (t, y)) q -
    vectorLaplacian (fun y => w (t, y)) q + scalarGradient (fun y => p (t, y)) q

theorem temporalDerivative_components {u} {t} {q}
    (ht : DifferentiableAt ℝ (fun s => u (s, chart q)) t) :
    temporalDerivative (velocityComponents u) t q =
      frame (-(q 1)) (temporalDerivative u t (chart q)) := by
  unfold temporalDerivative velocityComponents components
  change (fderiv ℝ ((frame (-(q 1))) ∘ (fun s => u (s, chart q))) t) 1 = _
  simp only [((frame (-(q 1))).hasFDerivAt.comp t ht.hasFDerivAt).fderiv]
  rfl

attribute [local simp] euclideanGradient

/-- Joint local C² regularity supplies all velocity slice hypotheses. -/
theorem navierStokesResidual_cylindrical
    {u : VelocityField} {p : PressureField} {t} {q}
    (hu : ContDiffAt ℝ 2 u (t, chart q))
    (hp : DifferentiableAt ℝ p (t, chart q)) (hr : 0 < q 0) :
    navierStokesResidual u p t (chart q) =
      frame (q 1) (cylindricalResidual (velocityComponents u) (pressurePullback p) t q) := by
  apply (fun {u : VelocityField} {p : PressureField} {t : ℝ} {q : Space}
      (hu : ContDiffAt ℝ 2 (fun x => u (t, x)) (chart q))
      (ht : DifferentiableAt ℝ (fun s => u (s, chart q)) t)
      (hp : DifferentiableAt ℝ (fun x => p (t, x)) (chart q))
      (hr : 0 < q 0) ↦ show navierStokesResidual u p t (chart q) =
        frame (q 1) (cylindricalResidual (velocityComponents u) (pressurePullback p) t q) by
      have hr' : q 0 ≠ 0 := ne_of_gt hr
      change temporalDerivative u t (chart q) +
        fderiv ℝ (fun x => u (t, x)) (chart q) (u (t, chart q)) -
        euclideanLaplacian (fun x => u (t, x)) (chart q) +
        euclideanGradient (fun x => p (t, x)) (chart q) = _
      rw [(show temporalDerivative u t (chart q) =
          frame (q 1) (temporalDerivative (velocityComponents u) t q) by rw [temporalDerivative_components ht, frame_inverse']), (fun {f : Space → Space} {q : Space}
          (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) ↦ show fderiv ℝ f (chart q) (f (chart q)) =
            frame (q 1) (vectorAdvection (components f) q) by
          have h := cartesianDerivative_components hf hr (components f q)
          have hA : frame (q 1) (components f q) = f (chart q) := frame_inverse' _ _
          rw [hA] at h
          unfold vectorAdvection
          rw [← h, frame_inverse']) (hu.differentiableAt (by norm_num)) hr', (fun {f : Space → Space} {q : Space}
          (hf : ContDiffAt ℝ 2 f (chart q)) (hr : q 0 ≠ 0) ↦ show euclideanLaplacian f (chart q) = frame (q 1) (vectorLaplacian (components f) q) by
          rw [← scalarLaplacian_pullback hf hr, ← encode_components,
            (fun {w : Space → Space} {q : Space}
              hw ↦ show scalarLaplacian (encode w) q = frame (q 1) (vectorLaplacian w q) by
                unfold scalarLaplacian vectorLaplacian
                rw [dCoord_dCoord_encode hw 0, dCoord_dCoord_encode hw 1,
                  dCoord_dCoord_encode hw 2, dCoord_encode (hw.differentiableAt (by norm_num)) 0]
                simp [coordinateVector, PiLp.single_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_smul, zero_pow (by norm_num : 2 ≠ 0),
                  add_zero, mul_one, one_pow, one_smul, map_add, map_smul]
                simp [scalarLaplacian, map_add, map_smul]
                module) (contDiffAt_components hf)]) hu hr',
        (fun {f : Space → ℝ} {q : Space}
          (hf : DifferentiableAt ℝ f (chart q)) (hr : q 0 ≠ 0) ↦ show euclideanGradient f (chart q) = frame (q 1) (scalarGradient (f ∘ chart) q) by
            unfold scalarGradient
            rw [dCoord_pullback hf 0, dCoord_pullback hf 1, dCoord_pullback hf 2, dCoord_chart_zero, dCoord_chart_one, dCoord_chart_two]
            ext i
            fin_cases i
            · simp [frame_apply, pack]
              field_simp [hr]
              linear_combination -(fderiv ℝ f (chart q) (EuclideanSpace.single 0 1)) *
                cos_sq_add_sin_sq (q 1)
            · simp [frame_apply, pack]
              field_simp [hr]
              linear_combination -(fderiv ℝ f (chart q) (EuclideanSpace.single 1 1)) *
                cos_sq_add_sin_sq (q 1)
            · simp [frame_apply]) hp hr']
      simp [cylindricalResidual, velocityComponents, pressurePullback, map_add, map_sub]
      rfl)
  · exact hu.comp (chart q) (contDiffAt_const.prodMk contDiffAt_id)
  · exact (hu.differentiableAt (by norm_num)).comp t
        (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact hp.comp (chart q) ((differentiableAt_const _).prodMk differentiableAt_id)
  · exact hr

theorem divergence_cylindrical {u} {t} {q}
    (hu : DifferentiableAt ℝ (fun x => u (t, x)) (chart q)) (hr : 0 < q 0) :
    spatialDivergence u t (chart q) =
      vectorDivergence (fun y => velocityComponents u (t, y)) q :=
  cartesianDivergence_components hu (ne_of_gt hr)

theorem dCoord_eventuallyEq {f g : Space → E} {q}
    (h : f =ᶠ[𝓝 q] g) i : dCoord i f =ᶠ[𝓝 q] dCoord i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun L => L (coordinateVector i)) hy

theorem scalarLaplacian_congr {f g : Space → E} {q}
    (h : f =ᶠ[𝓝 q] g) : scalarLaplacian f q = scalarLaplacian g q := by
  simp only [scalarLaplacian, dCoord_congr (dCoord_eventuallyEq h 0) 0,
    dCoord_congr h 0, dCoord_congr (dCoord_eventuallyEq h 1) 1,
    dCoord_congr (dCoord_eventuallyEq h 2) 2]

/-- Apply the coordinate law to an arbitrary locally specified cylindrical ansatz.
The velocity premise is an equality of values on a neighborhood, not an assumed
identity between derivatives or differential operators. -/
theorem navierStokesResidual_of_representation
    {u w : VelocityField} {p P : PressureField} {t} {q}
    (hu : ContDiffAt ℝ 2 u (t, chart q))
    (hp : DifferentiableAt ℝ p (t, chart q)) (hr : 0 < q 0)
    (hw : (fun tq : SpaceTime => u (tq.1, chart tq.2)) =ᶠ[𝓝 (t, q)]
      (fun tq => frame (tq.2 1) (w tq)))
    (hP : pressurePullback p =ᶠ[𝓝 (t, q)] P) :
    navierStokesResidual u p t (chart q) = frame (q 1) (cylindricalResidual w P t q) := by
  rw [navierStokesResidual_cylindrical hu hp hr, (fun {u v : VelocityField} {p P : PressureField}
      {t : ℝ} {q : Space} (hu : u =ᶠ[𝓝 (t, q)] v) (hp : p =ᶠ[𝓝 (t, q)] P) ↦ show cylindricalResidual u p t q = cylindricalResidual v P t q by
      have hs : (fun y => u (t, y)) =ᶠ[𝓝 q] (fun y => v (t, y)) :=
        hu.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
      have ht : (fun s => u (s, q)) =ᶠ[𝓝 t] (fun s => v (s, q)) :=
        hu.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
      have hps : (fun y => p (t, y)) =ᶠ[𝓝 q] (fun y => P (t, y)) :=
        hp.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
      unfold cylindricalResidual temporalDerivative vectorAdvection vectorLaplacian scalarGradient
      rw [ht.fderiv_eq]
      dsimp only
      rw [hs.eq_of_nhds]
      simp only [dCoord_congr hs 0, dCoord_congr hs 1, dCoord_congr hs 2,
        dCoord_congr hps 0, dCoord_congr hps 1, dCoord_congr hps 2, scalarLaplacian_congr hs]) (show velocityComponents u =ᶠ[𝓝 (t, q)] w by
            filter_upwards [hw] with tq hq
            change frame (-(tq.2 1)) (u (tq.1, chart tq.2)) = w tq
            rw [hq, frame_inverse]) hP]

theorem scalarLaplacian_map (L : E →L[ℝ] F) {f} {q}
    (hf : ContDiffAt ℝ 2 f q) :
    scalarLaplacian (fun y => L (f y)) q = L (scalarLaplacian f q) := by
  simp only [scalarLaplacian, (fun L {f : Space → E} {q : Space}
      (hf : ContDiffAt ℝ 2 f q) i ↦ show dCoord i (dCoord i (fun y => L (f y))) q = L (dCoord i (dCoord i f) q) by
      rw [dCoord_congr (show dCoord i (fun y => L (f y)) =ᶠ[𝓝 q] fun y => L (dCoord i f y) by
          filter_upwards [hf.eventually (by norm_num)] with y hy
          exact dCoord_map L (hy.differentiableAt (by norm_num)) i), dCoord_map L
        ((contDiffAt_dCoord hf (m := 1) (by norm_num) i).differentiableAt (by norm_num))]) L hf,
    dCoord_map L (hf.differentiableAt (by norm_num)), map_add, map_smul]

/-- The vector-valued scalar Laplacian has the expected actual scalar components. -/
theorem scalarLaplacian_component {w : Space → Space} {q}
    (hw : ContDiffAt ℝ 2 w q) j :
    scalarLaplacian (w · j) q = scalarLaplacian w q j :=
  scalarLaplacian_map (projection j) hw

end

end NavierStokes.CylindricalResidual
