module

public import NavierStokes.SimilarityCoordinates
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Group.Bounded
open Real

@[expose] public section

/-!
# Fixed-order bounds for the physical similarity coordinates

The inverse-coordinate jets are constructed from the actual inverse
Jacobian. Their normalized values extend smoothly to the compact set
`q = 1`, `|eta| ≤ 1`. Anisotropic homogeneity then gives a loss of at most
one power of `q` per physical derivative.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.PhysicalCoordinateBounds
open scoped Topology ContDiff BigOperators

open SimilarityCoordinates

abbrev Point := ℝ × (ℝ × ℝ)

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  le_of_inf_eq rfl

theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by aesop

noncomputable def D (a : ℝ) : ℝ := (1 - a) / 2

noncomputable def positiveTime : Set Point := {p | 0 < p.1}

noncomputable def qCoord (a : ℝ) (p : Point) : ℝ := coordinateQ a (p.1, p.2.2)

noncomputable def inverseCoordinates (a : ℝ) (p : Point) : Point := (qCoord a p, p.2)

noncomputable def inverseDifferential (a : ℝ) (y : Point) : Point →L[ℝ] Point :=
  (((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ × ℝ)).comp
    ((scalarSlope a y.2.2 y.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (2 * y.2.2 * y.1 ^ a / scalarSlope a y.2.2 y.1) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) +
    (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem inverseDifferential_apply a y v :
    inverseDifferential a y v =
      ((v.1 + 2 * y.2.2 * y.1 ^ a * v.2.2) / scalarSlope a y.2.2 y.1, v.2) := by
  apply Prod.ext
  · change (scalarSlope a y.2.2 y.1)⁻¹ * v.1 +
      (2 * y.2.2 * y.1 ^ a / scalarSlope a y.2.2 y.1) * v.2.2 + 0 = _
    ring
  · change (0 : ℝ × ℝ) + v.2 = v.2
    exact zero_add _

theorem positiveTime_isOpen : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_fst

theorem qCoord_pos {a} (ha : 0 < a) (ha1 : a < 1) {p}
    (hp : p ∈ positiveTime) : 0 < qCoord a p :=
  (coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp).1

theorem qCoord_contDiffAt {a} (ha : 0 < a) (ha1 : a < 1) {p}
    (hp : p ∈ positiveTime) : ContDiffAt ℝ ∞ (qCoord a) p :=
  (coordinateQ_smooth ha ha1 (p := (p.1, p.2.2)) hp).comp p
    (contDiffAt_fst.prodMk contDiffAt_snd.snd)

theorem inverseCoordinates_contDiffAt {a} (ha : 0 < a) (ha1 : a < 1) {p}
    (hp : p ∈ positiveTime) : ContDiffAt ℝ ∞ (inverseCoordinates a) p :=
  (qCoord_contDiffAt ha ha1 hp).prodMk contDiffAt_snd

theorem inverseCoordinates_slope_pos {a} (ha : 0 < a) (ha1 : a < 1) {p}
    (hp : p ∈ positiveTime) : 0 < scalarSlope a p.2.2 (qCoord a p) := by
  have hq := coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp
  exact scalarSlope_pos ha ha1 hq.1 (by change 0 < forwardScalar a p.2.2 (coordinateQ a (p.1, p.2.2)); rwa [hq.2])

theorem inverseCoordinates_hasFDerivAt {a} (ha : 0 < a) (ha1 : a < 1) {p}
    (hp : p ∈ positiveTime) :
    HasFDerivAt (inverseCoordinates a) (inverseDifferential a (inverseCoordinates a p)) p := by
  rw [(show inverseDifferential a (inverseCoordinates a p) =
      ((fderiv ℝ (coordinateQ a) (p.1, p.2.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) by
      apply ContinuousLinearMap.ext
      intro v
      rw [inverseDifferential_apply]
      change ((v.1 + 2 * p.2.2 * qCoord a p ^ a * v.2.2) /
        scalarSlope a p.2.2 (qCoord a p), v.2) =
        (fderiv ℝ (coordinateQ a) (p.1, p.2.2) (v.1, v.2.2), v.2)
      rw [coordinateQ_fderiv_apply ha ha1 (p := (p.1, p.2.2)) hp]
      rfl)]
  exact (((((coordinateQ_smooth ha ha1 (p := (p.1, p.2.2)) hp).differentiableAt (by simp)).hasFDerivAt).comp p (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd) : HasFDerivAt (fun p => (p.1, p.2.2))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p)).prodMk hasFDerivAt_snd)

theorem inverseDifferential_contDiffAt {a} {y}
    (hy : 0 < y.1) (hs : scalarSlope a y.2.2 y.1 ≠ 0) :
    ContDiffAt ℝ ∞ (inverseDifferential a) y := by
  have hm : ContDiffAt ℝ ∞ (fun y => scalarSlope a y.2.2 y.1) y := by
                                         apply (contDiffAt_const.sub (((contDiffAt_snd.snd.pow 2).mul contDiffAt_const).mul
                                           (contDiffAt_fst.rpow_const_of_ne hy.ne')))
  exact (contDiffAt_const.clm_comp (((hm.inv hs).smul contDiffAt_const).add
    ((((contDiffAt_const.mul contDiffAt_snd.snd).mul
        (contDiffAt_fst.rpow_const_of_ne hy.ne') : ContDiffAt ℝ ∞ (fun y => 2 * y.2.2 * y.1 ^ a) y).div hm hs).smul contDiffAt_const))).add contDiffAt_const

/-- Actual inverse jets, computed by recursively differentiating through
the inverse Jacobian. This definition assumes no derivative estimates. -/
noncomputable def inverseJet (a : ℝ) (g : Point → ℝ) :
    (n : ℕ) → Point → Point[×n]→L[ℝ] ℝ
  | 0, y => (continuousMultilinearCurryFin0 ℝ Point ℝ).symm (g y)
  | n + 1, y =>
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ => Point) ℝ).symm
      ((fderiv ℝ (inverseJet a g n) y).comp (inverseDifferential a y))

theorem inverseJet_contDiffAt {a} {g} {y}
    (hy : 0 < y.1) (hs : scalarSlope a y.2.2 y.1 ≠ 0)
    (hg : ContDiffAt ℝ ∞ g y) n :
    ContDiffAt ℝ ∞ (inverseJet a g n) y := by
  induction n with
  | zero =>
    exact hg.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ Point ℝ).symm : ℝ →L[ℝ] Point[×0]→L[ℝ] ℝ)
  | succ n ih =>
    exact ((ih.fderiv_right infty_add_one_le).clm_comp
      (inverseDifferential_contDiffAt hy hs)).continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Point) ℝ).symm :
          (Point →L[ℝ] Point[×n]→L[ℝ] ℝ) →L[ℝ] Point[×(n + 1)]→L[ℝ] ℝ)

theorem iteratedFDeriv_comp_inverse {a} (ha : 0 < a) (ha1 : a < 1)
    {g} (hg : ContDiffOn ℝ ∞ g positiveTime)
    n {p} (hp : p ∈ positiveTime) :
    iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) p =
      inverseJet a g n (inverseCoordinates a p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hq := qCoord_pos ha ha1 hp
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ => Point) ℝ).symm
      (fderiv ℝ (iteratedFDeriv ℝ n (g ∘ inverseCoordinates a)) p) = _
    rw [(show iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) =ᶠ[𝓝 p]
        (inverseJet a g n ∘ inverseCoordinates a) by
        filter_upwards [positiveTime_isOpen.mem_nhds hp] with p' hp'
        exact ih hp').fderiv_eq]
    rw [fderiv_comp p ((inverseJet_contDiffAt hq (inverseCoordinates_slope_pos ha ha1 hp).ne'
        (hg.contDiffAt (positiveTime_isOpen.mem_nhds
          (show inverseCoordinates a p ∈ positiveTime from hq))) n).differentiableAt (by simp))
      ((inverseCoordinates_contDiffAt ha ha1 hp).differentiableAt (by simp)),
      (inverseCoordinates_hasFDerivAt ha ha1 hp).fderiv]
    rfl

noncomputable def normalizedCompact (lo hi : ℝ) : Set Point :=
  ({1} : Set ℝ) ×ˢ (Icc lo hi ×ˢ Icc (-1 : ℝ) 1)

/-- The physical dilation: time and squared radius have weight one, while
the axial variable has weight `D = (1-a)/2`. -/
noncomputable def dilation (a r : ℝ) : Point →L[ℝ] Point :=
  (r • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((r • ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((r ^ D a) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

@[simp] theorem dilation_apply a r p :
    dilation a r p = (r * p.1, (r * p.2.1, r ^ D a * p.2.2)) := rfl

theorem dilation_positive {r} (hr : 0 < r) a {p}
    (hp : p ∈ positiveTime) : dilation a r p ∈ positiveTime := mul_pos hr hp

theorem qCoord_dilation {a r} (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    {p} (hp : p ∈ positiveTime) : qCoord a (dilation a r p) = r * qCoord a p := by
  apply (eq_coordinateQ ha ha1 (p := (r * p.1, r ^ D a * p.2.2))
    (mul_pos hr hp) (mul_pos hr (qCoord_pos ha ha1 hp)) ?_).symm
  rw [(fun {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (a z : ℝ) ↦ show forwardScalar a (r ^ D a * z) (r * q) = r * forwardScalar a z q by
      rw [forwardScalar, mul_rpow hr.le hq.le, mul_pow]
      calc
        _ = r * q - ((r ^ D a) ^ 2 * r ^ a) * (z ^ 2 * q ^ a) := by ring
        _ = _ := by rw [(show (r ^ D a) ^ 2 * r ^ a = r by
            rw [← rpow_mul_natCast hr.le, ← rpow_add hr]
            rw [(show D a * (2 : ℕ) + a = 1 by dsimp [D]; ring), rpow_one])]; dsimp [forwardScalar]; ring) hr (qCoord_pos ha ha1 hp)]
  exact congrArg (r * ·) (coordinateQ_spec ha ha1 (p := (p.1, p.2.2)) hp).2

theorem inverseCoordinates_dilation {a r} (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    {p} (hp : p ∈ positiveTime) :
    inverseCoordinates a (dilation a r p) = dilation a r (inverseCoordinates a p) := by
  apply Prod.ext
  · exact qCoord_dilation ha ha1 hr hp
  · rfl

noncomputable def etaCoord (a : ℝ) (p : Point) : ℝ := p.2.2 / qCoord a p ^ D a

noncomputable def xCoord (a : ℝ) (p : Point) : ℝ := p.2.1 / qCoord a p

theorem normalized_inverseCoordinates {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : p ∈ positiveTime) :
    inverseCoordinates a (dilation a (qCoord a p)⁻¹ p) =
      (1, (xCoord a p, etaCoord a p)) := by
  have hq := qCoord_pos ha ha1 hp
  rw [inverseCoordinates_dilation ha ha1 (inv_pos.2 hq) hp]
  simp only [dilation_apply, inverseCoordinates, xCoord, etaCoord, inv_rpow hq.le]
  ext <;> simp [hq.ne', div_eq_mul_inv, mul_comm]

theorem iteratedFDeriv_eq_of_eventuallyEq {F G : Point → ℝ} {p}
    (heq : F =ᶠ[𝓝 p] G) n : iteratedFDeriv ℝ n F p = iteratedFDeriv ℝ n G p := by
  simpa [iteratedFDerivWithin_univ] using (show F =ᶠ[𝓝[univ] p] G by simpa [nhdsWithin_univ] using heq).iteratedFDerivWithin_eq heq.self_of_nhds n

theorem norm_dilation_le {r} (hr : 0 ≤ r) a :
    ‖dilation a r‖ ≤ max r (r ^ D a) := by
  have hB : 0 ≤ max r (r ^ D a) := hr.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  simp only [dilation_apply, Prod.norm_def, norm_mul, norm_of_nonneg hr,
    norm_of_nonneg (rpow_nonneg hr _)]
  exact max_le
    (mul_le_mul (le_max_left _ _) (norm_fst_le v : ‖v.1‖ ≤ ‖v‖) (norm_nonneg _) hB)
    (max_le (mul_le_mul (le_max_left _ _) ((norm_fst_le v.2).trans (norm_snd_le v) : ‖v.2.1‖ ≤ ‖v‖) (norm_nonneg _) hB)
      (mul_le_mul (le_max_right _ _) ((norm_snd_le v.2).trans (norm_snd_le v) : ‖v.2.2‖ ≤ ‖v‖) (norm_nonneg _) hB))

noncomputable def scaleFactor (a qbig : ℝ) : ℝ := max 1 (qbig ^ (1 - D a))

theorem pullback_contDiffOn {a} (ha : 0 < a) (ha1 : a < 1)
    {g : Point → ℝ} (hg : ContDiffOn ℝ ∞ g positiveTime) :
    ContDiffOn ℝ ∞ (g ∘ inverseCoordinates a) positiveTime := by
  intro p hp
  exact ((hg.contDiffAt (positiveTime_isOpen.mem_nhds
    (show inverseCoordinates a p ∈ positiveTime from qCoord_pos ha ha1 hp))).comp p
      (inverseCoordinates_contDiffAt ha ha1 hp)).contDiffWithinAt

/-- A homogeneous smooth function of the inverse coordinates has loss at
most `n`, independent of its degree. No derivative bound is an input. -/
theorem homogeneous_derivative_bound {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {g} (hg : ContDiffOn ℝ ∞ g positiveTime)
    (hhom : ∀ r > 0, ∀ y ∈ positiveTime, g (dilation a r y) = r ^ b * g y)
    lo hi qbig n :
    ∃ C, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) p‖ ≤ C * qCoord a p ^ (b - n) := by
  let F := g ∘ inverseCoordinates a
  have hF := pullback_contDiffOn ha ha1 hg
  obtain ⟨K, hK, hA⟩ : ∃ C, 0 < C ∧ ∀ y ∈ normalizedCompact lo hi, ‖inverseJet a g n y‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact (normalizedCompact lo hi))).exists_bound_of_continuousOn (show ContinuousOn (inverseJet a g n) (normalizedCompact lo hi) by
        intro y hy
        have hq : 0 < y.1 := by rw [show y.1 = 1 from hy.1]; norm_num
        exact (inverseJet_contDiffAt hq ((fun {a lo hi : ℝ} (ha : 0 < a) (ha1 : a < 1)
          {y : Point} (hy : y ∈ normalizedCompact lo hi) ↦ show 0 < scalarSlope a y.2.2 y.1 by
            have hy1 : y.1 = 1 := hy.1
            have haz := mul_le_mul_of_nonneg_left (show y.2.2 ^ 2 ≤ 1 by nlinarith [hy.2.2.1, hy.2.2.2]) ha.le
            simp only [scalarSlope, hy1, one_rpow, mul_one]
            linarith) ha ha1 hy).ne'
          (hg.contDiffAt (positiveTime_isOpen.mem_nhds
            (show y ∈ positiveTime from hq))) n).continuousAt.continuousWithinAt)
    exact ⟨max C 0 + 1, by positivity, fun y hy => (hC y hy).trans (by linarith [le_max_left C 0])⟩
  refine ⟨K * scaleFactor a qbig ^ n, mul_pos hK (pow_pos ((lt_of_lt_of_le zero_lt_one (le_max_left _ _) : 0 < scaleFactor a qbig)) _), ?_⟩
  intro p hp hqb hx
  let q := qCoord a p
  let L := dilation a q⁻¹
  have hq : 0 < q := qCoord_pos ha ha1 hp
  have hLp : L p ∈ positiveTime := dilation_positive (inv_pos.2 hq) a hp
  rw [iteratedFDeriv_eq_of_eventuallyEq (show F =ᶠ[𝓝 p] q ^ b • (F ∘ L) by
      filter_upwards [positiveTime_isOpen.mem_nhds hp] with y hy
      change F y = q ^ b * F (L y)
      have he := (show ∀ r > 0, ∀ y ∈ positiveTime, F (dilation a r y) = r ^ b * F y by
          intro r hr y hy
          dsimp only [F, comp_apply]
          rw [inverseCoordinates_dilation ha ha1 hr hy]
          exact hhom r hr _ (qCoord_pos ha ha1 hy)) q hq (L y) (dilation_positive (inv_pos.2 hq) a hy)
      rwa [(fun {r : ℝ} hr a p ↦ show dilation a r (dilation a r⁻¹ p) = p by ext <;> simp [dilation_apply, inv_rpow hr.le, hr.ne', (rpow_pos_of_pos hr (D a)).ne']) hq] at he) n,
    iteratedFDeriv_const_smul_apply (((hF.contDiffAt (positiveTime_isOpen.mem_nhds hLp)).comp p L.contDiff.contDiffAt).of_le
        (nat_le_infty n) : ContDiffAt ℝ (n : WithTop ℕ∞) (F ∘ L) p),
    norm_smul (q ^ b : ℝ) (iteratedFDeriv ℝ n (F ∘ L) p),
    norm_of_nonneg (rpow_pos_of_pos hq b).le,
    (fun {F : Point → ℝ} {s : Set Point}
      (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (L : Point →L[ℝ] Point)
      n {p : Point} (hp : L p ∈ s) ↦ show iteratedFDeriv ℝ n (F ∘ L) p =
        (iteratedFDeriv ℝ n F (L p)).compContinuousLinearMap (fun _ => L) by
        have hs' := hs.preimage L.continuous
        have hd := L.iteratedFDerivWithin_comp_right hF hs.uniqueDiffOn hs'.uniqueDiffOn hp
          (nat_le_infty n)
        rwa [iteratedFDerivWithin_of_isOpen n hs' hp, iteratedFDerivWithin_of_isOpen n hs hp] at hd) positiveTime_isOpen hF L n hLp]
  calc
    _ ≤ q ^ b * (‖iteratedFDeriv ℝ n F (L p)‖ * ∏ _, ‖L‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (rpow_pos_of_pos hq b).le
    _ = q ^ b * (‖iteratedFDeriv ℝ n F (L p)‖ * ‖L‖ ^ n) := by simp
    _ ≤ q ^ b * (K * (scaleFactor a qbig / q) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (show ‖iteratedFDeriv ℝ n F (L p)‖ ≤ K by
          rw [iteratedFDeriv_comp_inverse ha ha1 hg n hLp]
          exact hA _ ((fun {a lo hi : ℝ} (ha : 0 < a) (ha1 : a < 1)
            {p : Point} (hp : p ∈ positiveTime) (hx : xCoord a p ∈ Icc lo hi) ↦ show inverseCoordinates a (dilation a (qCoord a p)⁻¹ p) ∈ normalizedCompact lo hi by
              rw [normalized_inverseCoordinates ha ha1 hp]
              refine ⟨rfl, hx, ?_⟩
              have he := coordinateEta_abs_lt_one ha ha1 (p := (p.1, p.2.2)) hp
              exact ⟨(abs_lt.1 he).1.le, (abs_lt.1 he).2.le⟩) ha ha1 hp hx)) (pow_le_pow_left₀ (norm_nonneg _) ((fun {a q qbig : ℝ} (ha : 0 < a) (hq : 0 < q)
          (hqb : q ≤ qbig) ↦ show ‖dilation a q⁻¹‖ ≤ scaleFactor a qbig / q by
            exact (norm_dilation_le (inv_nonneg.2 hq.le) a).trans (max_le (show q⁻¹ ≤ scaleFactor a qbig / q by
                rw [div_eq_mul_inv]
                change q⁻¹ ≤ max 1 (qbig ^ (1 - D a)) * q⁻¹
                simpa only [one_mul] using mul_le_mul_of_nonneg_right
                  (le_max_left (1 : ℝ) (qbig ^ (1 - D a))) (inv_nonneg.2 hq.le)) (show q⁻¹ ^ D a ≤ scaleFactor a qbig / q by
                rw [inv_rpow hq.le, ← rpow_neg hq.le]
                rw [show -D a = (1 - D a) - 1 by ring, rpow_sub_one hq.ne']
                exact div_le_div_of_nonneg_right ((rpow_le_rpow hq.le hqb (show 0 ≤ 1 - D a by dsimp [D]; linarith)).trans (le_max_right _ _) : q ^ (1 - D a) ≤ scaleFactor a qbig) hq.le))) ha hq hqb) n : ‖L‖ ^ n ≤ (scaleFactor a qbig / q) ^ n) (by positivity) hK.le)
        (rpow_pos_of_pos hq b).le
    _ = K * scaleFactor a qbig ^ n * q ^ (b - n) := by
      rw [rpow_sub hq, rpow_natCast, div_pow]
      ring

noncomputable def powerLift (b : ℝ) (y : Point) : ℝ := y.1 ^ b

noncomputable def etaLift (a : ℝ) (y : Point) : ℝ := y.2.2 / y.1 ^ D a

noncomputable def xLift (y : Point) : ℝ := y.2.1 / y.1

theorem powerLift_contDiffOn b : ContDiffOn ℝ ∞ (powerLift b) positiveTime := by
  intro y hy
  exact (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy)).contDiffWithinAt

theorem etaLift_contDiffOn a : ContDiffOn ℝ ∞ (etaLift a) positiveTime := by
  intro y hy
  exact (contDiffAt_snd.snd.div (contDiffAt_fst.rpow_const_of_ne (ne_of_gt hy))
    (rpow_pos_of_pos hy (D a)).ne').contDiffWithinAt

theorem xLift_contDiffOn : ContDiffOn ℝ ∞ xLift positiveTime := by
  intro y hy
  exact (contDiffAt_snd.fst.div contDiffAt_fst (ne_of_gt hy)).contDiffWithinAt

theorem powerLift_homogeneous a b {r} (hr : 0 < r)
    {y} (hy : y ∈ positiveTime) :
    powerLift b (dilation a r y) = r ^ b * powerLift b y :=
  mul_rpow hr.le (show 0 ≤ y.1 from le_of_lt hy)

theorem etaLift_homogeneous a {r} (hr : 0 < r)
    {y} (hy : y ∈ positiveTime) :
    etaLift a (dilation a r y) = r ^ (0 : ℝ) * etaLift a y := by
  dsimp [etaLift, dilation_apply]
  rw [mul_rpow hr.le (show 0 ≤ y.1 from le_of_lt hy), rpow_zero, one_mul]
  exact mul_div_mul_left _ _ (rpow_pos_of_pos hr (D a)).ne'

theorem xLift_homogeneous a {r} (hr : 0 < r)
    {y} (_hy : y ∈ positiveTime) :
    xLift (dilation a r y) = r ^ (0 : ℝ) * xLift y := by grind [xLift, dilation_apply, rpow_zero, one_mul, mul_div_mul_left]

/-- Every fixed real power has the same derivative loss `n`; its degree
remains explicitly in the weight `q^(b-n)`. -/
theorem power_derivative_bound {a} (ha : 0 < a) (ha1 : a < 1)
    (b lo hi qbig : ℝ) n :
    ∃ C, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (qCoord a · ^ b) p‖ ≤ C * qCoord a p ^ (b - n) :=
  homogeneous_derivative_bound ha ha1 (powerLift_contDiffOn b)
    (fun _r hr _y hy => powerLift_homogeneous a b hr hy) lo hi qbig n

theorem eta_derivative_bound {a} (ha : 0 < a) (ha1 : a < 1)
    lo hi qbig n :
    ∃ C, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (etaCoord a) p‖ ≤ C * qCoord a p ^ (-(n : ℝ)) := by
  have heq : etaLift a ∘ inverseCoordinates a = etaCoord a := rfl
  simpa [heq, zero_sub] using
    homogeneous_derivative_bound ha ha1 (etaLift_contDiffOn a)
      (fun _r hr _y hy => etaLift_homogeneous a hr hy) lo hi qbig n

noncomputable def timeReflection : Point ≃ₗᵢ[ℝ] Point where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.neg ℝ) (LinearEquiv.refl ℝ (ℝ × ℝ))
  norm_map' := by
    intro p
    change max ‖-p.1‖ ‖p.2‖ = max ‖p.1‖ ‖p.2‖
    rw [norm_neg]

noncomputable def timeShift (p : Point) : Point := (1 - p.1, p.2)

theorem timeShift_eq p :
    timeShift p = ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + timeReflection p := by aesop

theorem norm_iteratedFDeriv_timeShift (F : Point → ℝ) n p :
    ‖iteratedFDeriv ℝ n (F ∘ timeShift) p‖ = ‖iteratedFDeriv ℝ n F (timeShift p)‖ := by
  rw [(show (F ∘ timeShift) =
      (fun y => F (((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + y)) ∘ timeReflection by
      funext y
      exact congrArg F (timeShift_eq y)), timeReflection.norm_iteratedFDeriv_comp_right,
    iteratedFDeriv_comp_add_left, ← timeShift_eq]

/-- Physical coordinates use `(t,s,z)`. The exponent parameter here is
`a = 2h`, so these definitions agree with the coordinates used by NaturalCore. -/
noncomputable def physicalQ (a : ℝ) : Point → ℝ := qCoord a ∘ timeShift

noncomputable def physicalEta (a : ℝ) : Point → ℝ := etaCoord a ∘ timeShift

noncomputable def physicalX (a : ℝ) : Point → ℝ := xCoord a ∘ timeShift

theorem physicalQ_pos {a} (ha : 0 < a) (ha1 : a < 1) {p} (hp : p.1 < 1) :
    0 < physicalQ a p := qCoord_pos ha ha1 (sub_pos.2 hp)

theorem physicalEta_abs_lt_one {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : p.1 < 1) : |physicalEta a p| < 1 := coordinateEta_abs_lt_one ha ha1 (p := (1 - p.1, p.2.2)) (sub_pos.2 hp)

theorem physicalQ_contDiffAt {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalQ a) p := (qCoord_contDiffAt ha ha1 (p := timeShift p) (sub_pos.2 hp)).comp p
    ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)

theorem physicalEta_contDiffAt {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalEta a) p :=
  contDiffAt_snd.snd.div ((physicalQ_contDiffAt ha ha1 hp).rpow_const_of_ne
    (physicalQ_pos ha ha1 hp).ne') (rpow_pos_of_pos (physicalQ_pos ha ha1 hp) (D a)).ne'

theorem physicalX_contDiffAt {a} (ha : 0 < a) (ha1 : a < 1)
    {p} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (physicalX a) p :=
  contDiffAt_snd.fst.div (physicalQ_contDiffAt ha ha1 hp) (physicalQ_pos ha ha1 hp).ne'

theorem physical_power_derivative_bound {a} (ha : 0 < a) (ha1 : a < 1)
    (b lo hi qbig : ℝ) n :
    ∃ C, 0 < C ∧ ∀ p, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalQ a · ^ b) p‖ ≤
        C * physicalQ a p ^ (b - n) := by
  obtain ⟨C, hC, hA⟩ := power_derivative_bound ha ha1 b lo hi qbig n
  refine ⟨C, hC, ?_⟩
  intro p hp hq hx
  change ‖iteratedFDeriv ℝ n ((qCoord a · ^ b) ∘ timeShift) p‖ ≤ _
  rw [norm_iteratedFDeriv_timeShift]
  exact hA (timeShift p) (sub_pos.2 hp) hq hx

theorem physical_q_derivative_bound {a} (ha : 0 < a) (ha1 : a < 1)
    lo hi qbig n :
    ∃ C, 0 < C ∧ ∀ p, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalQ a) p‖ ≤ C * physicalQ a p ^ (1 - (n : ℝ)) := by
  obtain ⟨C, hC, hA⟩ : ∃ C, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (qCoord a) p‖ ≤ C * qCoord a p ^ (1 - (n : ℝ)) := by
    simpa [rpow_one] using power_derivative_bound ha ha1 1 lo hi qbig n
  refine ⟨C, hC, ?_⟩
  intro p hp hq hx
  rw [physicalQ, norm_iteratedFDeriv_timeShift]
  exact hA (timeShift p) (sub_pos.2 hp) hq hx

/-- One common constant controls all three coordinate functions, with the
same explicit loss `n`. The constant depends only on the fixed geometry
and the derivative order. -/
theorem physical_coordinate_derivative_bounds {a} (ha : 0 < a) (ha1 : a < 1)
    lo hi qbig n :
    ∃ C, 0 < C ∧ ∀ p, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalQ a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) ∧
      ‖iteratedFDeriv ℝ n (physicalEta a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) ∧
      ‖iteratedFDeriv ℝ n (physicalX a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) := by
  obtain ⟨Cq, hCq, hq⟩ := physical_q_derivative_bound ha ha1 lo hi qbig n
  obtain ⟨Ce, hCe, he⟩ : ∃ C, 0 < C ∧ ∀ p, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalEta a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) := by
    obtain ⟨C, hC, hA⟩ := eta_derivative_bound ha ha1 lo hi qbig n
    refine ⟨C, hC, ?_⟩
    intro p hp hq hx
    rw [physicalEta, norm_iteratedFDeriv_timeShift]
    exact hA (timeShift p) (sub_pos.2 hp) hq hx
  obtain ⟨Cx, hCx, hx⟩ : ∃ C, 0 < C ∧ ∀ p, p.1 < 1 →
      physicalQ a p ≤ qbig → physicalX a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (physicalX a) p‖ ≤ C * physicalQ a p ^ (-(n : ℝ)) := by
    obtain ⟨C, hC, hA⟩ : ∃ C, 0 < C ∧ ∀ p ∈ positiveTime, qCoord a p ≤ qbig → xCoord a p ∈ Icc lo hi →
        ‖iteratedFDeriv ℝ n (xCoord a) p‖ ≤ C * qCoord a p ^ (-(n : ℝ)) := by
      have heq : xLift ∘ inverseCoordinates a = xCoord a := rfl
      simpa [heq, sub_zero, zero_sub] using
        homogeneous_derivative_bound ha ha1 xLift_contDiffOn
          (fun _r hr _y hy => xLift_homogeneous a hr hy) lo hi qbig n
    refine ⟨C, hC, ?_⟩
    intro p hp hq hx
    rw [physicalX, norm_iteratedFDeriv_timeShift]
    exact hA (timeShift p) (sub_pos.2 hp) hq hx
  let B := max qbig 1
  let C := max (Cq * B) (max Ce Cx)
  have hqC : Cq * B ≤ C := le_max_left _ _
  refine ⟨C, (mul_pos hCq (lt_of_lt_of_le zero_lt_one (le_max_right _ _) : 0 < B)).trans_le hqC, ?_⟩
  intro p hp hqb hxp
  have hpq := physicalQ_pos ha ha1 hp
  have hw : 0 ≤ physicalQ a p ^ (-(n : ℝ)) := (rpow_pos_of_pos hpq _).le
  refine ⟨?_, (he p hp hqb hxp).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) : Ce ≤ C) hw),
    (hx p hp hqb hxp).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _) : Cx ≤ C) hw)⟩
  calc
    _ ≤ Cq * physicalQ a p ^ (1 - (n : ℝ)) := hq p hp hqb hxp
    _ = (Cq * physicalQ a p) * physicalQ a p ^ (-(n : ℝ)) := by
      rw [sub_eq_add_neg, rpow_add hpq, rpow_one]
      ring
    _ ≤ (Cq * B) * physicalQ a p ^ (-(n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hqb.trans (le_max_left _ _)) hCq.le) hw
    _ ≤ C * physicalQ a p ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_right hqC hw

end NavierStokes.PhysicalCoordinateBounds
