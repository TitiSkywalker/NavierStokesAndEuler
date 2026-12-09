module

public import NavierStokes.TerminalEdgeFactor
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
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
public import Lean.Meta.Tactic.NormCast

@[expose] public section

/-!
# The first slow-order stress at the terminal edge

The source is the angular axial-viscosity term.  Its primitive is the actual
backward integral with weight `R²`.  The coefficient chart is `(η,δ)`, including
both endpoints `η=±1`; its heat carrier uses the genuine smooth heat extension.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open scoped BigOperators
open NavierStokes.OutgoingTail NavierStokes.TerminalStress
open NavierStokes.TerminalEdgeFactor

namespace NavierStokes.SlowFirstOrderEdge
open scoped Topology ContDiff
open scoped BigOperators

noncomputable def beta (d : TailData) (η : ℝ) : ℝ :=
  (2 * CoordinateAlgebra.D d.h * η * profileChi d η -
    (1 - η ^ 2) * deriv (profileChi d) η) / profileL d η

noncomputable def taperSecondFactor (d : TailData) (x : ℝ) : ℝ :=
  -8 * taperSlopeFactor d x + 3 * x ^ 2 * taperSlopeFactor d x -
    x ^ 3 * deriv (taperSlopeFactor d) x

/-- The normalized negative axial-viscosity source, before radial integration. -/
noncomputable def profileSource (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * deriv (tailShapeDeriv d) (3 - y.2) +
      beta d y.1 * tailShapeDeriv d (3 - y.2))

noncomputable def sourceFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  -profileCarrier C d y0 y *
    (profileChi d y.1 ^ 2 * taperSecondFactor d y.2 +
      beta d y.1 * y.2 ^ 3 * taperSlopeFactor d y.2)

noncomputable def primitiveCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  (profileRadius y0 y.2 ^ 3 / 2) * sourceFactor C d y0 y

theorem primitiveCoefficient_contDiff C d y0 :
    ContDiff ℝ ∞ (primitiveCoefficient C d y0) := (((profileRadius_contDiff y0).comp contDiff_snd).pow 3).div_const 2 |>.mul
    ((show ContDiff ℝ ∞ (sourceFactor C d y0) by
        exact (profileCarrier_contDiff C d y0).neg.mul
          (((((profileChi_contDiff d).comp contDiff_fst).pow 2).mul
            (((((contDiff_const.mul (taperSlopeFactor_contDiff d)).add
                ((contDiff_const.mul (contDiff_id.pow 2)).mul (taperSlopeFactor_contDiff d))).sub
                ((contDiff_id.pow 3).mul (contDiff_infty_iff_deriv.1 (taperSlopeFactor_contDiff d)).2) : ContDiff ℝ ∞ (taperSecondFactor d))).comp contDiff_snd)).add
            ((((((((contDiff_const.mul contDiff_id).mul (profileChi_contDiff d)).sub
                ((contDiff_const.sub (contDiff_id.pow 2)).mul
                  (contDiff_infty_iff_deriv.1 (profileChi_contDiff d)).2)).div
                (profileL_contDiff d) (fun η => (profileL_pos d η).ne') : ContDiff ℝ ∞ (beta d))).comp contDiff_fst).mul (contDiff_snd.pow 3)).mul
              ((taperSlopeFactor_contDiff d).comp contDiff_snd)))))

/-- The source in the positive normalized radial variable `R=√(2X)`. -/
noncomputable def radialSource (C : ℝ) (d : TailData) (y0 η R : ℝ) : ℝ :=
  profileSource C d y0 (η, edgeCoordinate (profileRadius y0 0) R)

/-- The genuine backward weighted radial primitive, with the stress sign convention. -/
noncomputable def radialStress (C : ℝ) (d : TailData) (y0 η R : ℝ) : ℝ :=
  backwardStress (radialSource C d y0 η) R

noncomputable def profileStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  radialStress C d y0 y.1 (profileRadius y0 y.2)

noncomputable def stressFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  ParametricFlatFactor.factor 4 6 (primitiveCoefficient C d y0) y / profileRadius y0 y.2 ^ 2

theorem stressFactor_contDiff C d y0 :
    ContDiff ℝ ∞ (stressFactor C d y0) :=
  (ParametricFlatFactor.factor_contDiff (by norm_num : (0 : ℝ) < 4) 6
    (primitiveCoefficient_contDiff C d y0)).div
    (((profileRadius_contDiff y0).comp contDiff_snd).pow 2)
    (fun y => (pow_pos (profileRadius_pos y0 y.2) 2).ne')

theorem profileRadius_eq y0 x :
    profileRadius y0 x = profileRadius y0 0 * Real.exp (-x / 2) := by
  simp [profileRadius]

theorem edgeCoordinate_profileRadius y0 x :
    edgeCoordinate (profileRadius y0 0) (profileRadius y0 x) = x := by
  rw [profileRadius_eq y0 x]
  unfold edgeCoordinate
  rw [mul_div_cancel_left₀ _ (profileRadius_pos y0 0).ne', Real.log_exp]
  ring

theorem profileStress_factorization C d y0 y :
    profileStress C d y0 y = (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * stressFactor C d y0 y := by
  rw [(fun C d y0 y ↦ show profileStress C d y0 y =
        ParametricFlatFactor.primitive 4 6 (primitiveCoefficient C d y0) y /
          profileRadius y0 y.2 ^ 2 by
      rw [profileStress, (fun (y0 η : ℝ)
       {R : ℝ} (hR : 0 < R) ↦ show radialStress C d y0 η R =
       ParametricFlatFactor.primitive 4 6 (primitiveCoefficient C d y0)
       (η, edgeCoordinate (profileRadius y0 0) R) / R ^ 2 by
          unfold radialStress backwardStress
          congr 1
          unfold ParametricFlatFactor.primitive
          rw [← radialFlatDensity_integral (by norm_num : (0 : ℝ) < 4)
            (profileRadius_pos y0 0) hR 6
            ((ParametricFlatFactor.coefficient_slice_contDiff
              (primitiveCoefficient_contDiff C d y0) η).continuous)]
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          exact (fun (y0 η : ℝ) {R : ℝ} (hR : 0 < R) ↦ show R ^ 2 * radialSource C d y0 η R =
           radialFlatDensity 4 6 (fun x => primitiveCoefficient C d y0 (η, x))
           (profileRadius y0 0) R by
              rw [radialSource, (fun C d y0 y ↦ show profileSource C d y0 y = (FlatCutoff.edge 4 y.2 / y.2 ^ 6) * sourceFactor C d y0 y by
                  rw [profileSource, (fun d x ↦ show deriv (tailShapeDeriv d) (3 - x) =
                        (FlatCutoff.edge 4 x / x ^ 6) * taperSecondFactor d x by
                      let W : ℝ → ℝ := fun u => FlatCutoff.edge 4 u / u ^ 3
                      have hW : ContDiff ℝ ∞ W := FlatCutoff.edge_div_pow_contDiff (by norm_num) 3
                      have hL := ((tailShapeDeriv_contDiff d).differentiable (by simp) (3 - x)).hasDerivAt.comp x
                        ((hasDerivAt_id x).const_sub 3)
                      change HasDerivAt (fun u => tailShapeDeriv d (3 - u))
                        (deriv (tailShapeDeriv d) (3 - x) * -1) x at hL
                      rw [(funext (tailShapeDeriv_factorization d) : (fun u => tailShapeDeriv d (3 - u)) = fun u => W u * taperSlopeFactor d u)] at hL
                      have hh := hL.unique (((hW.differentiable (by simp) x).hasDerivAt).mul
                          ((taperSlopeFactor_contDiff d).differentiable (by simp) x).hasDerivAt)
                      simp [mul_neg_one] at hh
                      by_cases hx : x = 0
                      · subst x
                        simp [(show deriv W 0 = 0 by
                            apply norm_eq_zero.1
                            simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
                              norm_zero] using (congrArg norm (EdgeWeightJets.edge_div_pow_iteratedFDeriv_zero
                                  (by norm_num : (0 : ℝ) < 4) 3 1))), (show W 0 = 0 by simp [W]), zero_mul, add_zero] at hh
                        simp [FlatCutoff.edge_zero, zero_pow (by norm_num : 6 ≠ 0), div_zero, zero_mul]
                        linarith
                      · have hdW := ((FlatPrimitive.edge_hasDerivAt (by norm_num : (0 : ℝ) < 4) x).div
                          ((hasDerivAt_id x).pow 3) (pow_ne_zero 3 hx)).deriv
                        change deriv W x = _ at hdW
                        rw [(show deriv W x = (8 * FlatCutoff.edge 4 x -
                            3 * x ^ 2 * FlatCutoff.edge 4 x) / x ^ 6 by
                            rw [hdW]
                            dsimp [id]
                            norm_num
                            field_simp [hx])] at hh
                        calc
                          _ = -((8 * FlatCutoff.edge 4 x - 3 * x ^ 2 * FlatCutoff.edge 4 x) / x ^ 6 *
                              taperSlopeFactor d x + (FlatCutoff.edge 4 x / x ^ 3) *
                                deriv (taperSlopeFactor d) x) := by dsimp [W] at hh; linarith
                          _ = _ := by unfold taperSecondFactor; field_simp [hx] ; ring), tailShapeDeriv_factorization]
                  unfold sourceFactor
                  by_cases hx : y.2 = 0
                  · simp [hx]
                  · field_simp [hx])]
              simp [radialFlatDensity, FlatPrimitive.integrand, primitiveCoefficient,
                (fun y0 {R : ℝ} (hR : 0 < R) ↦ show profileRadius y0 (edgeCoordinate (profileRadius y0 0) R) = R by
                    rw [profileRadius_eq]
                    rw [(show -edgeCoordinate (profileRadius y0 0) R / 2 =
                        Real.log (R / profileRadius y0 0) by unfold edgeCoordinate; ring), Real.exp_log (div_pos hR (profileRadius_pos y0 0))]
                    field_simp [(profileRadius_pos y0 0).ne']) y0 hR]
              by_cases hx : edgeCoordinate (profileRadius y0 0) R = 0
              · simp [hx]
              · field_simp [hR.ne', hx]) y0 η (hR.trans hu)) y0 y.1 (profileRadius_pos y0 y.2),
        edgeCoordinate_profileRadius]), ParametricFlatFactor.primitive_eq_scale_mul_factor]
  unfold FlatPrimitive.scale stressFactor
  by_cases hx : y.2 = 0
  · simp [hx]
  · field_simp [hx, (profileRadius_pos y0 y.2).ne']

theorem profileStress_contDiff C d y0 :
    ContDiff ℝ ∞ (profileStress C d y0) := by
  rw [(funext (profileStress_factorization C d y0) : profileStress C d y0 = EdgeWeightJets.weighted 4 3 (stressFactor C d y0))]
  exact EdgeWeightJets.weighted_contDiff (by norm_num) 3 (stressFactor_contDiff C d y0)

/-! ## The actual `(X,η)` profile coordinates -/

noncomputable def xChart (y0 : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (w.2, y0 + 3 - Real.log w.1)

noncomputable def stressX (C : ℝ) (d : TailData) (y0 : ℝ) (w : ℝ × ℝ) : ℝ :=
  profileStress C d y0 (xChart y0 w)

theorem xChart_contDiffOn y0 :
    ContDiffOn ℝ ∞ (xChart y0) {w | 0 < w.1} := by
  intro w hw
  exact (contDiffAt_snd.prodMk (contDiffAt_const.sub
    (contDiffAt_fst.log (show w.1 ≠ 0 from ne_of_gt hw)))).contDiffWithinAt

theorem stressX_contDiffOn C d y0 :
    ContDiffOn ℝ ∞ (stressX C d y0) {w | 0 < w.1} :=
  (profileStress_contDiff C d y0).comp_contDiffOn (xChart_contDiffOn y0)

/-- The two logarithmic Gaussian factors specified in (20). -/
noncomputable def zeta (cL a y0 X : ℝ) : ℝ :=
  FlatCutoff.edge cL (Real.log (X / a)) * FlatCutoff.edge 4 (y0 + 3 - Real.log X)

noncomputable def edgeDistance (a y0 X : ℝ) : ℝ :=
  min 1 (min (Real.log (X / a)) (y0 + 3 - Real.log X))

theorem stressX_zero_outside C d y0
    {X} (hX : Real.exp (y0 + 3) ≤ X) η : stressX C d y0 (X, η) = 0 := by
  have hl := Real.log_le_log (Real.exp_pos (y0 + 3)) hX
  rw [Real.log_exp] at hl
  exact (fun {y : ℝ × ℝ} hy ↦ show profileStress C d y0 y = 0 by rw [profileStress_factorization, FlatCutoff.edge_of_nonpos 4 hy, zero_div, zero_mul]) (by dsimp [xChart]; linarith)

/-- The full weight from (20), with the lesser of the two log distances and one.
The only geometric condition is that the closed outer collar avoids the inner edge. -/
theorem stressX_weighted_jets C d y0 n
    {b a cL} (hb : 0 < b) (ha : 0 < a) (hcL : 0 < cL)
    (hcollar : a < Real.exp (y0 + 3 - b)) :
    ∃ M, 0 < M ∧ ∃ N, ∀ X ∈ Ico (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)),
      ∀ η ∈ Icc (-1 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤
          M * zeta cL a y0 X / edgeDistance a y0 X ^ N := by
  let l := Real.log (Real.exp (y0 + 3 - b) / a)
  have hl : 0 < l := Real.log_pos ((one_lt_div ha).2 hcollar)
  let e := FlatCutoff.edge cL l
  have he : 0 < e := FlatCutoff.edge_pos cL hl
  obtain ⟨A, hA, N, hG⟩ : ∃ M, 0 < M ∧ ∃ N, ∀ X ∈ Ico (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)),
      ∀ η ∈ Icc (-1 : ℝ) 1,
        ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤
          M * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N := by
    let K := Icc (Real.exp (y0 + 3 - b)) (Real.exp (y0 + 3)) ×ˢ Icc (-1 : ℝ) 1
    have hS : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
    have hKS : K ⊆ {w | 0 < w.1} := fun w hw =>
      (Real.exp_pos _).trans_le hw.1.1
    obtain ⟨D, hD, hC⟩ := (fun {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S K : Set E}
        (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (hK : IsCompact K) (hKS : K ⊆ S) n ↦ show ∃ D, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ D by
        choose A hA hB using (show ∀ i, ∃ A, 0 ≤ A ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ A by
            intro i
            obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ((show ContinuousOn (iteratedFDeriv ℝ i f) S by
                intro x hx
                exact ((hf.contDiffAt (hS.mem_nhds hx)).iteratedFDeriv_right
                    (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i f) x).continuousAt.continuousWithinAt).mono hKS)
            exact ⟨max A 0, le_max_right _ _, fun x hx => (hA x hx).trans (le_max_left _ _)⟩)
        refine ⟨1 + ∑ i ∈ Finset.range (n + 1), A i, ?_, ?_⟩
        · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hA i))
        · intro i hi x hx
          have hs := Finset.single_le_sum (fun j _ => hA j)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
          exact (hB i x hx).trans (by linarith)) hS (xChart_contDiffOn y0)
      (isCompact_Icc.prod isCompact_Icc) hKS n
    obtain ⟨A, hA, N, hF⟩ : ∃ M, 0 < M ∧ ∃ N, ∀ i ≤ n, ∀ η ∈ Icc (-1 : ℝ) 1,
        ∀ x, 0 < x → x ≤ b →
          ‖iteratedFDeriv ℝ i (profileStress C d y0) (η, x)‖ ≤
            M * FlatCutoff.edge 4 x / x ^ N := by
      rw [(funext (profileStress_factorization C d y0) : profileStress C d y0 = EdgeWeightJets.weighted 4 3 (stressFactor C d y0))]
      exact EdgeWeightJets.edge_mul_iteratedFDeriv_bound (by norm_num) 3
        (stressFactor_contDiff C d y0) isCompact_Icc n hb
    refine ⟨(n.factorial : ℝ) * A * D ^ n, by positivity, N, ?_⟩
    intro X hX η hη
    have hXp : 0 < X := (Real.exp_pos _).trans_le hX.1
    have hl := Real.log_le_log (Real.exp_pos (y0 + 3 - b)) hX.1
    have hu := Real.log_lt_log hXp hX.2
    rw [Real.log_exp] at hl hu
    have hc := norm_iteratedFDerivWithin_comp_le (profileStress_contDiff C d y0).contDiffOn
      (xChart_contDiffOn y0) (EdgeWeightJets.nat_le_infty n) uniqueDiffOn_univ hS.uniqueDiffOn
      (mapsTo_univ _ _) (show (X, η) ∈ {w | 0 < w.1} from hXp)
      (C := A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N)
      (D := D)
      (by
        intro i hi
        rw [iteratedFDerivWithin_univ]
        exact hF i hi η hη _ (show 0 < y0 + 3 - Real.log X by linarith) (show y0 + 3 - Real.log X ≤ b by linarith))
      (by
        intro i hi hin
        rw [iteratedFDerivWithin_of_isOpen i hS hXp]
        exact (hC i hin (X, η) ⟨⟨hX.1, hX.2.le⟩, hη⟩).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
    rw [iteratedFDerivWithin_of_isOpen n hS hXp] at hc
    change ‖iteratedFDeriv ℝ n (stressX C d y0) (X, η)‖ ≤ _ at hc
    convert! hc using 1
    ring
  refine ⟨A / e, div_pos hA he, N, ?_⟩
  intro X hX η hη
  have hE : l ≤ Real.log (X / a) :=
    Real.log_le_log (div_pos (Real.exp_pos _) ha) (div_le_div_of_nonneg_right hX.1 ha.le)
  have hu := Real.log_lt_log ((Real.exp_pos _).trans_le hX.1 : 0 < X) hX.2
  rw [Real.log_exp] at hu
  have ho : 0 < y0 + 3 - Real.log X := by linarith
  have hd : 0 < edgeDistance a y0 X := lt_min zero_lt_one (lt_min (hl.trans_le hE : 0 < Real.log (X / a)) ho)
  calc
    _ ≤ A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) / (y0 + 3 - Real.log X) ^ N :=
      hG X hX η hη
    _ ≤ ((A / e) * zeta cL a y0 X) / (y0 + 3 - Real.log X) ^ N :=
      div_le_div_of_nonneg_right (show A * FlatCutoff.edge 4 (y0 + 3 - Real.log X) ≤ (A / e) * zeta cL a y0 X by
          unfold zeta
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (show A ≤ (A / e) * FlatCutoff.edge cL (Real.log (X / a)) by
              calc
                A = (A / e) * e := by field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left ((fun {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) ↦ show FlatCutoff.edge c x ≤ FlatCutoff.edge c y by
                    rw [FlatCutoff.edge_of_pos c hx, FlatCutoff.edge_of_pos c (hx.trans_le hxy)]
                    apply Real.exp_le_exp.2
                    simp only [neg_div]
                    apply neg_le_neg
                    exact div_le_div_of_nonneg_left hc (sq_pos_of_pos hx) (by nlinarith)) hcL.le hl hE : e ≤ FlatCutoff.edge cL (Real.log (X / a))) (div_nonneg hA.le he.le))
            (FlatCutoff.edge_nonneg 4 (y0 + 3 - Real.log X))) (pow_nonneg ho.le N)
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (div_nonneg hA.le he.le)
        (mul_nonneg (FlatCutoff.edge_nonneg _ _) (FlatCutoff.edge_nonneg _ _)))
      (pow_pos hd N) (pow_le_pow_left₀ hd.le ((min_le_right _ _).trans (min_le_right _ _) : edgeDistance a y0 X ≤ y0 + 3 - Real.log X) N)

/-! ## Literal axial derivatives in physical coordinates -/

open SimilarityProfile

abbrev PhysicalPoint := SimilarityProfile.PhysicalPoint

noncomputable def physicalChi (d : TailData) (p : PhysicalPoint) : ℝ :=
  q d.h p ^ (-CoordinateAlgebra.D d.h) * profileChi d (eta d.h p)

theorem physicalChi_eq_logScale d {p} (ht : p.1 < 1) :
    physicalChi d p = TerminalPressure.logScaleDerivative d.h p := by
  rw [TerminalPressure.logScaleDerivative_eq (q_pos d.h_pos d.h_lt_half ht)]
  unfold physicalChi profileChi
  rw [profileL_eq d (eta_sq_lt_one d.h_pos d.h_lt_half ht).le,
    Real.rpow_neg (q_pos d.h_pos d.h_lt_half ht).le]
  ring

theorem physicalChi_hasDerivAt_z d {p : PhysicalPoint} (ht : p.1 < 1) :
    HasDerivAt (fun z => physicalChi d (p.1, (p.2.1, z)))
      (-(q d.h p ^ (-2 * CoordinateAlgebra.D d.h) * beta d (eta d.h p))) p.2.2 := by
  have hq := q_pos d.h_pos d.h_lt_half ht
  apply (((q_hasDerivAt_z d.h_pos d.h_lt_half ht).rpow_const
      (p := -CoordinateAlgebra.D d.h) (Or.inl hq.ne')).mul (((profileChi_contDiff d).differentiable (by simp) (eta d.h p)).hasDerivAt.comp p.2.2
          (eta_hasDerivAt_z d.h_pos d.h_lt_half ht))).congr_deriv
  have he := CoordinateAlgebra.axial_chain_coefficient hq (-CoordinateAlgebra.D d.h)
    d.h (eta d.h p) 0 (profileChi d (eta d.h p)) 0 (deriv (profileChi d) (eta d.h p))
  simp [zero_mul, zero_add] at he
  calc
    _ = q d.h p ^ (-CoordinateAlgebra.D d.h - CoordinateAlgebra.D d.h) *
        CoordinateAlgebra.axialCoeff (-CoordinateAlgebra.D d.h) d.h (eta d.h p)
          0 (profileChi d (eta d.h p)) 0 (deriv (profileChi d) (eta d.h p)) := by
      simpa [Function.comp_apply, Prod.eta, mul_left_comm, mul_assoc] using he
    _ = _ := by
      rw [show -CoordinateAlgebra.D d.h - CoordinateAlgebra.D d.h =
        -2 * CoordinateAlgebra.D d.h by ring]
      unfold CoordinateAlgebra.axialCoeff beta CoordinateAlgebra.d
      rw [profileL_eq d (eta_sq_lt_one d.h_pos d.h_lt_half ht).le]
      ring

noncomputable def physicalTaper (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  tailShape d (Real.log (X d.h p) - y0)

theorem physicalTaper_second_z d y0 {p : PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1) :
    deriv (deriv (fun z => physicalTaper d y0 (p.1, (p.2.1, z)))) p.2.2 =
      q d.h p ^ (-2 * CoordinateAlgebra.D d.h) *
        (profileChi d (eta d.h p) ^ 2 * deriv (tailShapeDeriv d) (Real.log (X d.h p) - y0) +
          beta d (eta d.h p) * tailShapeDeriv d (Real.log (X d.h p) - y0)) := by
  rw [(show deriv (fun z => physicalTaper d y0 (p.1, (p.2.1, z))) =
      fun z => -physicalChi d (p.1, (p.2.1, z)) *
        tailShapeDeriv d (Real.log (X d.h (p.1, (p.2.1, z))) - y0) by
       funext z
       exact ((fun {p : PhysicalPoint}
      (ht : p.1 < 1) (hs : 0 < p.2.1) ↦ show HasDerivAt (fun z => physicalTaper d y0 (p.1, (p.2.1, z)))
      (-physicalChi d p * tailShapeDeriv d (Real.log (X d.h p) - y0)) p.2.2 by
           apply ((tailShape_hasDerivAt d (Real.log (X d.h p) - y0)).comp p.2.2
               ((TerminalPressure.logX_hasDerivAt_z d.h_pos d.h_lt_half ht hs).sub_const y0)).congr_deriv
           rw [physicalChi_eq_logScale d ht]
           ring) (p := (p.1, (p.2.1, z))) ht hs).deriv)]
  have hd := (physicalChi_hasDerivAt_z d ht).fun_neg.fun_mul (((tailShapeDeriv_contDiff d).differentiable (by simp)
      (Real.log (X d.h p) - y0)).hasDerivAt.comp p.2.2
        ((TerminalPressure.logX_hasDerivAt_z d.h_pos d.h_lt_half ht hs).sub_const y0))
  simp only [Function.comp_def, Prod.eta] at hd
  rw [hd.deriv, ← physicalChi_eq_logScale d ht]
  calc
    _ = q d.h p ^ (-2 * CoordinateAlgebra.D d.h) * beta d (eta d.h p) *
        tailShapeDeriv d (Real.log (X d.h p) - y0) +
        physicalChi d p ^ 2 * deriv (tailShapeDeriv d) (Real.log (X d.h p) - y0) := by ring
    _ = _ := by rw [(show physicalChi d p ^ 2 = q d.h p ^ (-2 * CoordinateAlgebra.D d.h) *
      profileChi d (eta d.h p) ^ 2 by
        unfold physicalChi
        rw [mul_pow, pow_two (q d.h p ^ _), ← Real.rpow_add (q_pos d.h_pos d.h_lt_half ht)]
        rw [show -CoordinateAlgebra.D d.h + -CoordinateAlgebra.D d.h =
          -2 * CoordinateAlgebra.D d.h by ring])]; ring

theorem profileS_xChart y0 {w} (hX : 0 < w.1) :
    profileS y0 (xChart y0 w).2 = w.1 := by
  unfold profileS xChart
  rw [show y0 + 3 - (y0 + 3 - Real.log w.1) = Real.log w.1 by ring, Real.exp_log hX]

theorem physicalHeat_eq_profileCarrier C d y0
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    physicalHeat C (1 + d.h) p =
      q d.h p ^ (-CoordinateAlgebra.A d.h) *
        profileCarrier C d y0 (xChart y0 (inner d.h p)) := by
  have hq := q_pos d.h_pos d.h_lt_half ht
  have hη := eta_sq_lt_one d.h_pos d.h_lt_half ht
  have hS := profileS_xChart y0 (w := SimilarityProfile.inner d.h p) (div_pos hs hq : 0 < X d.h p)
  have hZ : profileZ y0 (xChart y0 (inner d.h p)) = 2 * (1 - p.1) / p.2.1 := by
    unfold profileZ
    rw [hS]
    exact PhysicalHeatCoordinates.heat_argument d.h_pos d.h_lt_half ht hs
  have ha : RadialHeatProfile.spatialExponent (1 + d.h) = -CoordinateAlgebra.A d.h := by
    unfold RadialHeatProfile.spatialExponent CoordinateAlgebra.A
    ring
  rw [profileCarrier, HeatProfileExtension.extension_eq_profile _ (show 0 ≤ profileZ y0 (xChart y0 (inner d.h p)) by
      rw [hZ]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 ht.le)) hs.le), hZ, hS, ha]
  unfold physicalHeat RadialHeatProfile.spatialProfile
  rw [ha]
  calc
    _ = C * (p.2.1 ^ (-CoordinateAlgebra.A d.h) *
        RadialHeatProfile.profile (1 + d.h) (2 * (1 - p.1) / p.2.1)) := rfl
    _ = _ := by rw [← (show q d.h p ^ (-CoordinateAlgebra.A d.h) *
      X d.h p ^ (-CoordinateAlgebra.A d.h) = p.2.1 ^ (-CoordinateAlgebra.A d.h) by
        unfold X
        rw [Real.div_rpow hs.le hq.le]
        field_simp [(Real.rpow_pos_of_pos hq (-CoordinateAlgebra.A d.h)).ne'])]; dsimp [SimilarityProfile.inner]; ring

/-- Literal physical angular velocity on the switched terminal collar. -/
noncomputable def physicalAngular (C : ℝ) (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  physicalHeat C (1 + d.h) p * physicalTaper d y0 p

/-- Literal negative second axial derivative; no independent jet is supplied. -/
noncomputable def physicalSource (C : ℝ) (d : TailData) (y0 : ℝ) (p : PhysicalPoint) : ℝ :=
  -deriv (deriv (fun z => physicalAngular C d y0 (p.1, (p.2.1, z)))) p.2.2

/-- The residual order is `q^(-A-1+2h)`, before one radial integration. -/
theorem physicalSource_scaled C d y0 {p}
    (ht : p.1 < 1) (hs : 0 < p.2.1) :
    physicalSource C d y0 p =
      q d.h p ^ (-CoordinateAlgebra.A d.h - 1 + 2 * d.h) *
        profileSource C d y0 (xChart y0 (inner d.h p)) := by
  rw [(fun {p : PhysicalPoint} ↦ show physicalSource C d y0 p =
   -physicalHeat C (1 + d.h) p *
   deriv (deriv (fun z => physicalTaper d y0 (p.1, (p.2.1, z)))) p.2.2 by
      change -deriv (deriv (fun z => physicalHeat C (1 + d.h) p *
        physicalTaper d y0 (p.1, (p.2.1, z)))) p.2.2 = _
      rw [deriv_const_mul_field', deriv_const_mul_field]
      ring), physicalTaper_second_z d y0 ht hs,
    physicalHeat_eq_profileCarrier C d y0 ht hs]
  rw [(show -CoordinateAlgebra.A d.h - 1 + 2 * d.h =
      -CoordinateAlgebra.A d.h + (-2 * CoordinateAlgebra.D d.h) by
      unfold CoordinateAlgebra.D
      ring), Real.rpow_add (q_pos d.h_pos d.h_lt_half ht)]
  simp [profileSource, xChart, SimilarityProfile.inner]
  rw [show 3 - (y0 + 3 - Real.log (X d.h p)) = Real.log (X d.h p) - y0 by ring]
  ring

theorem profileRadius_xChart y0 {w} (hX : 0 < w.1) :
    profileRadius y0 (xChart y0 w).2 = Real.sqrt (2 * w.1) := by
  have hh := profileRadius_square y0 (xChart y0 w).2
  rw [profileS_xChart y0 hX] at hh
  have hs := Real.sq_sqrt (show 0 ≤ 2 * w.1 by positivity)
  nlinarith [profileRadius_pos y0 (xChart y0 w).2, Real.sqrt_nonneg (2 * w.1)]

theorem stressX_eq_radialStress C d y0
    {w} (hX : 0 < w.1) :
    stressX C d y0 w = radialStress C d y0 w.2 (Real.sqrt (2 * w.1)) := by
  unfold stressX profileStress
  rw [profileRadius_xChart y0 hX]
  rfl

noncomputable def physicalScale (d : TailData) (t z : ℝ) : ℝ := q d.h (t, (0, z))
noncomputable def physicalEta (d : TailData) (t z : ℝ) : ℝ := eta d.h (t, (0, z))

theorem physicalScale_pos d {t z} (ht : t < 1) :
    0 < physicalScale d t z := q_pos d.h_pos d.h_lt_half ht

theorem physicalSource_radial_scaled C d y0
    {t r z} (ht : t < 1) (hr : 0 < r) :
    physicalSource C d y0 (radiusPoint t r z) =
      physicalScale d t z ^ (-CoordinateAlgebra.A d.h - 1 + 2 * d.h) *
        radialSource C d y0 (physicalEta d t z) (r / Real.sqrt (physicalScale d t z)) := by
  rw [physicalSource_scaled C d y0 ht (by dsimp [radiusPoint]; positivity)]
  unfold radialSource
  rw [(fun {R : ℝ} hR ↦ show edgeCoordinate (profileRadius y0 0) R = y0 + 3 - Real.log (R ^ 2 / 2) by
      have hr := profileRadius_xChart y0 (w := (R ^ 2 / 2, (0 : ℝ))) (show 0 < R ^ 2 / 2 by positivity)
      rw [(show Real.sqrt (2 * (R ^ 2 / 2)) = R by rw [show 2 * (R ^ 2 / 2) = R ^ 2 by ring, Real.sqrt_sq hR.le])] at hr
      calc
        _ = edgeCoordinate (profileRadius y0 0)
            (profileRadius y0 (xChart y0 (R ^ 2 / 2, (0 : ℝ))).2) := by rw [hr]
        _ = _ := edgeCoordinate_profileRadius y0 _) (div_pos hr (Real.sqrt_pos.2 (physicalScale_pos d ht))),
    (fun {Q R : ℝ} (hQ : 0 < Q) ↦ show (R / Real.sqrt Q) ^ 2 / 2 = (R ^ 2 / 2) / Q by
        rw [div_pow, Real.sq_sqrt hQ.le]
        ring) (physicalScale_pos d ht)]
  rfl

end NavierStokes.SlowFirstOrderEdge
