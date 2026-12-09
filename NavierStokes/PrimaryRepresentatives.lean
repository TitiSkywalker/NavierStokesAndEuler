module

public import NavierStokes.UniformCone
public import NavierStokes.SimilarityHomogeneity
public import NavierStokes.PartitionedCovariance
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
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
public import Lean.Meta.Tactic.NormCast
public import Mathlib.Topology.UniformSpace.HeineCantor
open Real

@[expose] public section

/-!
# Actual grid representatives and uniform primary reference parameters

Representatives are selected in the intersection of the actual closed mask
support and the fixed closed active set. The enlarged-box distance is then a
consequence of the mesh, rather than a hypothesis on the selected point.
-/

noncomputable section

namespace NavierStokes.PrimaryRepresentatives

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

abbrev Slow := PhaseCalculus.Slow
abbrev Plane := MovingFrameODE.Plane
abbrev Grid := SlotColoring.Grid
abbrev Label := PartitionedCovariance.UnsignedLabel
abbrev Position := SlotColoring.Position

noncomputable def position (q : Slow) : Position := ![q.1, q.2.1, q.2.2]
noncomputable def slow (x : Position) : Slow := (x 0, (x 1, x 2))

@[simp] theorem position_slow x : position (slow x) = x :=
  List.ofFn_inj.1 rfl

@[simp] theorem slow_position q : slow (position q) = q := rfl

theorem position_smooth : ContDiff ℝ ∞ position := by
  apply contDiff_pi.2
  intro j
  fin_cases j
  · exact contDiff_fst
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd

noncomputable def nativeMask (n : ℕ) (k : Grid) (q : Slow) : ℝ :=
  SquaredPartition.slowMask n k (position q)

noncomputable def gridBox (n : ℕ) (k : Grid) (a : ℝ) : Set Slow :=
  {q | ∀ j, |position q j - SquaredPartition.nativeSpacing n * (k j : ℝ)| ≤
    a * SquaredPartition.nativeSpacing n}

theorem nativeMask_smooth n k : ContDiff ℝ ∞ (nativeMask n k) :=
  (SquaredPartition.slowMask_smooth n k).comp position_smooth

theorem nativeMask_tsupport_subset {n} (hn : 1 ≤ n) k :
    tsupport (nativeMask n k) ⊆ gridBox n k 1 := by
  apply closure_minimal _ ((fun n k a ↦ show IsClosed (gridBox n k a) by
      simp [gridBox, ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le
        (((continuous_apply j).comp position_smooth.continuous).sub continuous_const).abs continuous_const) n k 1)
  intro q hq j
  have hj := SquaredPartition.slowMask_tsupport_subset hn k (subset_closure hq : position q ∈ tsupport (SquaredPartition.slowMask n k)) j (mem_univ _)
  change |position q j - SquaredPartition.nativeSpacing n * (k j : ℝ)| ≤
    1 * SquaredPartition.nativeSpacing n
  rw [one_mul, abs_le]
  constructor <;> linarith [hj.1, hj.2]

theorem gridBox_distance {n} {k} {a b} {q q₀}
    (hq : q ∈ gridBox n k a) (h₀ : q₀ ∈ gridBox n k b) :
    ‖q - q₀‖ ≤ (a + b) * SquaredPartition.nativeSpacing n := by
  rw [← slow_position q, ← slow_position q₀]
  apply (fun {x y : Position} {c : ℝ}
      (h : ∀ j, |x j - y j| ≤ c) ↦ show ‖slow x - slow y‖ ≤ c by
      change max |x 0 - y 0| (max |x 1 - y 1| |x 2 - y 2|) ≤ c
      exact max_le (h 0) (max_le (h 1) (h 2)))
  intro j
  have ht := abs_sub_le (position q j)
    (SquaredPartition.nativeSpacing n * (k j : ℝ)) (position q₀ j)
  rw [abs_sub_comm (SquaredPartition.nativeSpacing n * (k j : ℝ))] at ht
  linarith [hq j, h₀ j]

/-- Exactly the labels whose closed mask support meets the closed active set. -/
noncomputable def ActiveLabel (K : Set Slow) :=
  {L : Label // 1 ≤ L.1 ∧ (K ∩ tsupport (nativeMask L.1 L.2)).Nonempty}

noncomputable def representative (K : Set Slow) (L : ActiveLabel K) : Slow :=
  Classical.choose L.property.2

theorem representative_mem K L : representative K L ∈ K :=
  (Classical.choose_spec L.property.2).1

theorem representative_mem_tsupport K L :
    representative K L ∈ tsupport (nativeMask L.val.1 L.val.2) :=
  (Classical.choose_spec L.property.2).2

/-- The sharp bound furnished by a one-mesh support and a two-mesh pad. -/
theorem representative_enlarged_distance K L
    {q} (hq : q ∈ gridBox L.val.1 L.val.2 2) :
    ‖q - representative K L‖ ≤ 3 / ChartScales.S L.val.1 ^ 3 := by
  have h₀ := nativeMask_tsupport_subset L.property.1 L.val.2 (representative_mem_tsupport K L)
  simpa [show (2 : ℝ) + 1 = 3 by norm_num, SquaredPartition.nativeSpacing,
    div_eq_mul_inv] using gridBox_distance hq h₀

noncomputable def normalizedSlow (D : ℝ) (n : ℕ) (x : Position) : Slow :=
  slow (SquaredPartition.slowCoordinates D n x)

theorem width_eq_scaled_spacing D n j :
    SlotColoring.width D j n = ChartScales.Q n ^ SlotColoring.axisExponent D j *
      SquaredPartition.nativeSpacing n := by
  unfold SlotColoring.width
  rw [SlotColoring.spacing_eq_scaled_mesh]
  simp [ChartScales.Q, SquaredPartition.nativeSpacing, ChartScales.S, one_div]

theorem physicalMask_nativeMask D (L : Label) q (x : Position) :
    PartitionedCovariance.mask D L q x = SquaredPartition.dyadicMask (L.1 : ℤ) q *
      nativeMask L.1 L.2 (normalizedSlow D L.1 x) := by aesop

/-- Every nonzero actual physical mask on the active set produces one of
the labels for which the representative was constructed. -/
theorem physicalMask_active K D (L : Label)
    (hL : 1 ≤ L.1) {q} {x}
    (hx : normalizedSlow D L.1 x ∈ K) (hm : PartitionedCovariance.mask D L q x ≠ 0) :
    ∃ A : ActiveLabel K, A.val = L := by
  refine ⟨⟨L, hL, normalizedSlow D L.1 x, hx, ?_⟩, rfl⟩
  apply subset_closure
  rw [physicalMask_nativeMask] at hm
  exact (mul_ne_zero_iff.1 hm).2

theorem grid_mesh_tendsto_zero :
    Tendsto (fun n => 3 / ChartScales.S n ^ 3) atTop (𝓝 0) := by
  have hS : Tendsto (fun n => ChartScales.S n ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp PhaseEstimates.chart_S_tendsto_atTop
  have hi : Tendsto (fun n => (ChartScales.S n ^ 3)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    hS.inv_tendsto_atTop
  simpa [div_eq_mul_inv, mul_zero] using hi.const_mul (3 : ℝ)

/-! ## Reference frame and exact unstable-mode parameters -/

noncomputable def normalDirection (g : Plane) : Plane := ‖g‖⁻¹ • g
noncomputable def transverseDirection (g : Plane) : Plane :=
  -MovingFrameODE.quarterTurn (normalDirection g)
noncomputable def coupling (F : ℝ) (g : Plane) : ℝ := 2 * F * normalDirection g 0
noncomputable def lambda0 (F : ℝ) (g : Plane) : ℝ :=
  sqrt (-(coupling F g) * (coupling F g + ‖g‖))
noncomputable def c0 (F : ℝ) (g : Plane) : ℝ := lambda0 F g / coupling F g

/-- Primitive strict shear conditions. The last inequality is the positive
opening of the unstable two-dimensional reference system. -/
structure ReferenceCone (F : ℝ) (g : Plane) : Prop where
  frequency_pos : 0 < F
  theta_neg : g 0 < 0
  opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2

theorem ReferenceCone.shear_ne_zero {F} {g} (h : ReferenceCone F g) : g ≠ 0 := by
  intro hg
  simpa [hg] using h.theta_neg

/-- The manuscript's shear coordinates give the primitive reference cone
from `a > 0` and `a²+b² > 2a`. -/
theorem referenceCone_of_shear_coordinates {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 * a < a ^ 2 + b ^ 2) : ReferenceCone F (F • !₂[-a, b]) := by
  refine ⟨hF, ?_, ?_⟩
  · change F * -a < 0
    exact mul_neg_of_pos_of_neg hF (neg_neg_of_pos ha)
  · have hn := ViscousPropagator.plane_norm_sq (F • !₂[-a, b])
    change ‖F • !₂[-a, b]‖ ^ 2 = (F * -a) ^ 2 + (F * b) ^ 2 at hn
    change 0 < 2 * F * (F * -a) + ‖F • !₂[-a, b]‖ ^ 2
    rw [hn]
    linarith [mul_pos (sq_pos_of_pos hF) (sub_pos.2 hv)]

theorem normalDirection_unit {g} (hg : g ≠ 0) : ‖normalDirection g‖ = 1 := by grind [normalDirection, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀, norm_ne_zero_iff]

theorem transverseDirection_unit {g} (hg : g ≠ 0) : ‖transverseDirection g‖ = 1 := by
  rw [transverseDirection, norm_neg, PhaseEstimates.quarterTurn_norm, normalDirection_unit hg]

theorem quarterTurn_transverseDirection g :
    MovingFrameODE.quarterTurn (transverseDirection g) = normalDirection g := by
  rw [transverseDirection, map_neg, MovingFrameODE.quarterTurn_square, neg_neg]

theorem norm_smul_normalDirection {g} (hg : g ≠ 0) :
    ‖g‖ • normalDirection g = g := by
  rw [normalDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), one_smul]

theorem transverseDirection_inner_shear g :
    ⟪transverseDirection g, g⟫_ℝ = 0 := by grind [transverseDirection, normalDirection, map_smul, inner_neg_left, real_inner_smul_left, real_inner_comm, MovingFrameODE.inner_quarterTurn_self]

theorem coupling_eq F g : coupling F g = (2 * F * g 0) / ‖g‖ := by
  rw [coupling, (fun g ↦ show normalDirection g 0 = g 0 / ‖g‖ by simp [normalDirection, div_eq_mul_inv, mul_comm])]
  ring

theorem ReferenceCone.coupling_neg {F} {g} (h : ReferenceCone F g) :
    coupling F g < 0 := by grind [coupling_eq, div_neg_of_neg_of_pos, mul_neg_of_pos_of_neg, h.frequency_pos, h.theta_neg, norm_pos_iff, h.shear_ne_zero]

theorem ReferenceCone.coupling_add_norm_pos {F} {g} (h : ReferenceCone F g) :
    0 < coupling F g + ‖g‖ := by
  have hg := norm_pos_iff.2 h.shear_ne_zero
  rw [(show coupling F g + ‖g‖ = (2 * F * g 0 + ‖g‖ ^ 2) / ‖g‖ by grind [coupling_eq])]
  exact div_pos h.opening_pos hg

theorem ReferenceCone.lambda0_pos {F} {g} (h : ReferenceCone F g) :
    0 < lambda0 F g := sqrt_pos.2 (mul_pos (neg_pos.2 h.coupling_neg) h.coupling_add_norm_pos)

theorem ReferenceCone.lambda0_sq {F} {g} (h : ReferenceCone F g) :
    lambda0 F g ^ 2 = -(coupling F g) * (coupling F g + ‖g‖) := sq_sqrt (mul_pos (neg_pos.2 h.coupling_neg) h.coupling_add_norm_pos).le

theorem ReferenceCone.c0_neg {F} {g} (h : ReferenceCone F g) : c0 F g < 0 :=
  div_neg_of_pos_of_neg h.lambda0_pos h.coupling_neg

theorem ReferenceCone.lambda0_div_c0 {F} {g} (h : ReferenceCone F g) :
    lambda0 F g / c0 F g = 2 * F * normalDirection g 0 := by
  rw [c0, div_div_eq_mul_div, mul_div_cancel_left₀ _ h.lambda0_pos.ne']
  rfl

theorem ReferenceCone.lambda0_mul_c0 {F} {g} (h : ReferenceCone F g) :
    lambda0 F g * c0 F g = -(2 * F * normalDirection g 0 + ‖g‖) := by
  change lambda0 F g * (lambda0 F g / coupling F g) = -(coupling F g + ‖g‖)
  rw [← mul_div_assoc, ← pow_two, h.lambda0_sq]
  field_simp [h.coupling_neg.ne]

section Continuity

variable {X : Type*} [TopologicalSpace X] {K : Set X} {F : X → ℝ} {g : X → Plane}

theorem normalDirection_continuousOn (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q => normalDirection (g q)) K := (hg.norm.inv₀ (fun q hq => norm_ne_zero_iff.2 (hne q hq))).smul hg

theorem transverseDirection_continuousOn (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q => transverseDirection (g q)) K :=
  (MovingFrameODE.quarterTurn.continuous.comp_continuousOn
    (normalDirection_continuousOn hg hne)).neg

theorem coupling_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q => coupling (F q) (g q)) K := (continuousOn_const.mul hF).mul
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (normalDirection_continuousOn hg hne))

theorem lambda0_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hne : ∀ q ∈ K, g q ≠ 0) : ContinuousOn (fun q => lambda0 (F q) (g q)) K := by
  have hc := coupling_continuousOn hF hg hne
  exact (hc.neg.mul (hc.add hg.norm)).sqrt

theorem c0_continuousOn (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q)) : ContinuousOn (fun q => c0 (F q) (g q)) K :=
  (lambda0_continuousOn hF hg (fun q hq => (hc q hq).shear_ne_zero)).div
    (coupling_continuousOn hF hg (fun q hq => (hc q hq).shear_ne_zero))
    (fun q hq => (hc q hq).coupling_neg.ne)

end Continuity

noncomputable def parameterScalars (F : Slow → ℝ) (g : Slow → Plane) (q : Slow) : Fin 9 → ℝ :=
  ![q.1, F q, ‖g q‖, lambda0 (F q) (g q), c0 (F q) (g q),
    q.1⁻¹, ‖g q‖⁻¹, (lambda0 (F q) (g q))⁻¹, (c0 (F q) (g q))⁻¹]

theorem parameterScalars_continuousOn {K} {F} {g}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hR : ∀ q ∈ K, 0 < q.1)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q)) : ContinuousOn (parameterScalars F g) K := by
  have hn : ∀ q ∈ K, g q ≠ 0 := fun q hq => (hc q hq).shear_ne_zero
  have hA := lambda0_continuousOn hF hg hn
  have hc0 := c0_continuousOn hF hg hc
  apply continuousOn_pi.2
  intro i
  fin_cases i
  · exact continuous_fst.continuousOn
  · exact hF
  · exact hg.norm
  · exact hA
  · exact hc0
  · exact continuous_fst.continuousOn.inv₀ (fun q hq => (hR q hq).ne')
  · exact hg.norm.inv₀ (fun q hq => norm_ne_zero_iff.2 (hn q hq))
  · exact hA.inv₀ (fun q hq => (hc q hq).lambda0_pos.ne')
  · exact hc0.inv₀ (fun q hq => (hc q hq).c0_neg.ne)

/-- The same constant controls every representative parameter and reciprocal. -/
structure ParameterBounds (M R F : ℝ) (g : Plane) : Prop where
  radius : R ≤ M
  frequency : |F| ≤ M
  shear : ‖g‖ ≤ M
  lambda : lambda0 F g ≤ M
  ratio : |c0 F g| ≤ M
  radius_inv : R⁻¹ ≤ M
  shear_inv : ‖g‖⁻¹ ≤ M
  lambda_inv : (lambda0 F g)⁻¹ ≤ M
  ratio_inv : |c0 F g|⁻¹ ≤ M

attribute [local simp] parameterScalars

theorem compact_parameter_bounds {K} (hK : IsCompact K)
    {F} {g : Slow → Plane} (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hR : ∀ q ∈ K, 0 < q.1) (hc : ∀ q ∈ K, ReferenceCone (F q) (g q)) :
    ∃ M, 1 ≤ M ∧ ∀ q ∈ K, ParameterBounds M q.1 (F q) (g q) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (parameterScalars_continuousOn hF hg hR hc)
  refine ⟨max 1 B, le_max_left _ _, fun q hq => ?_⟩
  have hb (i : Fin 9) : |parameterScalars F g q i| ≤ max 1 B := (norm_le_pi_norm (parameterScalars F g q) i).trans
      ((hB q hq).trans (le_max_right _ _))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [abs_of_pos (hR q hq)] using hb 0
  · simpa using hb 1
  · simpa using hb 2
  · simpa [abs_of_pos (hc q hq).lambda0_pos] using hb 3
  · simpa using hb 4
  · simpa [abs_of_pos (inv_pos.2 (hR q hq))] using hb 5
  · simpa using hb 6
  · simpa [abs_of_pos (inv_pos.2 (hc q hq).lambda0_pos)] using hb 7
  · simpa [abs_inv] using hb 8

theorem reciprocal_lower {M x : ℝ} (hM : 0 < M) (hx : 0 < x) (h : x⁻¹ ≤ M) :
    M⁻¹ ≤ x := by
  have hb := mul_le_mul_of_nonneg_right h hx.le
  rw [inv_mul_cancel₀ hx.ne'] at hb
  have he : M * M⁻¹ = 1 := mul_inv_cancel₀ hM.ne'
  nlinarith

theorem ParameterBounds.mono {M M' R F} {g}
    (h : ParameterBounds M R F g) (hMM' : M ≤ M') : ParameterBounds M' R F g :=
  ⟨h.radius.trans hMM', h.frequency.trans hMM', h.shear.trans hMM', h.lambda.trans hMM',
    h.ratio.trans hMM', h.radius_inv.trans hMM', h.shear_inv.trans hMM',
    h.lambda_inv.trans hMM', h.ratio_inv.trans hMM'⟩

theorem ParameterBounds.positive_lower {M R F} {g}
    (h : ParameterBounds M R F g) (hM : 1 ≤ M) (hR : 0 < R) (hc : ReferenceCone F g) :
    M⁻¹ ≤ R ∧ M⁻¹ ≤ ‖g‖ ∧ M⁻¹ ≤ lambda0 F g ∧ M⁻¹ ≤ |c0 F g| := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  exact ⟨reciprocal_lower hM0 hR h.radius_inv,
    reciprocal_lower hM0 (norm_pos_iff.2 hc.shear_ne_zero) h.shear_inv,
    reciprocal_lower hM0 hc.lambda0_pos h.lambda_inv,
    reciprocal_lower hM0 (abs_pos.2 hc.c0_neg.ne) h.ratio_inv⟩

/-! ## A fixed compact set from the actual normalized similarity range -/

/-- Normalized active points, including the limiting time face `T = 0`. -/
noncomputable def activeReference (h a b : ℝ) : Set Slow :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ ∃ q ∈ Icc (1 / 2 : ℝ) 2,
    SimilarityCoordinates.forwardScalar (2 * h) p.2.1 q = p.2.2 ∧
      p.1 ^ 2 / (2 * q) ∈ Icc a b}

noncomputable def referenceBox (a b : ℝ) : Set Slow :=
  Icc (sqrt a) (2 * sqrt b) ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)

noncomputable def referenceCompact (h a b : ℝ) : Set Slow := closure (activeReference h a b)

theorem activeReference_subset_box {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : activeReference h a b ⊆ referenceBox a b := by
  rintro p ⟨hR, hT, q, hq, he, hX⟩
  have hq0 : 0 < q := by linarith [hq.1]
  have hp : 0 < q ^ (2 * h) := rpow_pos_of_pos hq0 _
  have hC : q ^ (2 * h) * (q ^ (1 - 2 * h) - p.2.1 ^ 2) = p.2.2 := by
    rw [← SimilarityCoordinates.forwardScalar_factor hq0]
    exact he
  have hZ : p.2.1 ^ 2 ≤ q ^ (1 - 2 * h) := by
    nlinarith only [hh, hh1, hR, hT, hq, he, hX, hq0, hp, hC]
  have hD : q ^ (1 - 2 * h) ≤ 2 := by
    calc
      q ^ (1 - 2 * h) ≤ (2 : ℝ) ^ (1 - 2 * h) :=
        rpow_le_rpow hq0.le hq.2 (by linarith)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one _
  have hF := (le_div_iff₀ (show 0 < 2 * q by positivity)).1 hX.1
  have hE := (div_le_iff₀ (show 0 < 2 * q by positivity)).1 hX.2
  have hA : a ≤ p.1 ^ 2 := by
    nlinarith only [hq.1, ha, hab, hR, hT, he, hX, hC, hZ, hF, hE]
  have hB : p.1 ^ 2 ≤ 4 * b := by
    nlinarith [hq.2]
  have hsa := sq_sqrt ha.le
  have hsb := sq_sqrt (ha.trans_le hab : 0 < b).le
  have hTq : p.2.2 ≤ q := by
    dsimp [SimilarityCoordinates.forwardScalar] at he
    nlinarith only [sq_nonneg p.2.1, hR, hT, hq, he, hX, hq0, hp, hC, hZ, hD, hF, hE, hA, hB]
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨hT, hTq.trans hq.2⟩⟩⟩
  · nlinarith only [sqrt_nonneg a, ha, hab, hR, hT, he, hX, hC, hZ, hF, hE, hA, hB, hsa, hTq]
  · nlinarith only [sqrt_nonneg b, hab, hR, hT, he, hX, hC, hZ, hF, hE, hA, hB, hsb, hTq]
  · nlinarith
  · nlinarith

theorem referenceCompact_subset_box {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : referenceCompact h a b ⊆ referenceBox a b :=
  closure_minimal (activeReference_subset_box hh hh1 ha hab)
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))

theorem referenceCompact_isCompact {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : IsCompact (referenceCompact h a b) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    isClosed_closure (referenceCompact_subset_box hh hh1 ha hab)

theorem referenceCompact_radius_pos {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) {q} (hq : q ∈ referenceCompact h a b) : 0 < q.1 := (sqrt_pos.2 ha).trans_le (referenceCompact_subset_box hh hh1 ha hab hq).1.1

/-- One explicit convex chart containing the whole normalized compact set. -/
noncomputable def baseChart (a b : ℝ) : Set Slow :=
  Ioo (sqrt a / 2) (2 * sqrt b + 1) ×ˢ
    (Ioo (-3 : ℝ) 3 ×ˢ Ioo (-1 : ℝ) 3)

theorem baseChart_open a b : IsOpen (baseChart a b) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem referenceCompact_subset_baseChart {h a b} (hh : 0 ≤ h) (hh1 : h < 1 / 2)
    (ha : 0 < a) (hab : a ≤ b) : referenceCompact h a b ⊆ baseChart a b := by
  intro q hq
  obtain ⟨hR, hZ, hT⟩ := referenceCompact_subset_box hh hh1 ha hab hq
  have hsa := sqrt_pos.2 ha
  exact ⟨⟨by linarith [hR.1], by linarith [hR.2]⟩,
    ⟨⟨by linarith [hZ.1], by linarith [hZ.2]⟩,
      ⟨by linarith [hT.1], by linarith [hT.2]⟩⟩⟩

theorem normalizedSlow_coordinates D n x :
    normalizedSlow D n x =
      (x 0 / ChartScales.Q n ^ (1 / 2 : ℝ), (x 1 / ChartScales.Q n ^ D, x 2 / ChartScales.Q n)) := by
  simp [normalizedSlow, slow, SquaredPartition.slowCoordinates, SlotColoring.axisExponent]

/-- The physical similarity equation and the actual dyadic mask put every
active point into the same compact reference set, independent of its label. -/
theorem physicalMask_normalized_mem {h a b} (L : Label) {q} {x : Position}
    (hq : 0 < q) (hR : 0 ≤ x 0) (hT : 0 ≤ x 2)
    (he : SimilarityCoordinates.forwardScalar (2 * h) (x 1) q = x 2)
    (hX : x 0 ^ 2 / (2 * q) ∈ Icc a b)
    (hm : PartitionedCovariance.mask (CoordinateAlgebra.D h) L q x ≠ 0) :
    normalizedSlow (CoordinateAlgebra.D h) L.1 x ∈ referenceCompact h a b := by
  apply subset_closure
  have hQ := ChartScales.Q_pos L.1
  rw [physicalMask_nativeMask] at hm
  have hd : q ∈ support (SquaredPartition.dyadicMask (L.1 : ℤ)) := (mul_ne_zero_iff.1 hm).1
  rw [SquaredPartition.dyadicMask_support, SquaredPartition.integerQ_nat] at hd
  have hqn : q / ChartScales.Q L.1 ∈ Icc (1 / 2 : ℝ) 2 := by
    constructor
    · apply (le_div_iff₀ hQ).2
      linarith [hd.1]
    · exact (div_le_iff₀ hQ).2 hd.2.le
  have hs := SimilarityHomogeneity.forwardScalar_scale hQ (div_pos hq hQ) (2 * h)
    (x 1 / ChartScales.Q L.1 ^ CoordinateAlgebra.D h)
  have hD : (1 - 2 * h) / 2 = CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    ring
  rw [hD, mul_div_cancel₀ _ (rpow_pos_of_pos hQ _ : 0 < ChartScales.Q L.1 ^ CoordinateAlgebra.D h).ne', mul_div_cancel₀ _ hQ.ne', he] at hs
  have hA : SimilarityCoordinates.forwardScalar (2 * h)
      (x 1 / ChartScales.Q L.1 ^ CoordinateAlgebra.D h) (q / ChartScales.Q L.1) =
      x 2 / ChartScales.Q L.1 := by
    apply (eq_div_iff hQ.ne').2
    linarith [hs]
  have hC : (ChartScales.Q L.1 ^ (1 / 2 : ℝ)) ^ 2 = ChartScales.Q L.1 := by
    rw [← rpow_mul_natCast hQ.le]
    norm_num
  have hB : (x 0 / ChartScales.Q L.1 ^ (1 / 2 : ℝ)) ^ 2 /
      (2 * (q / ChartScales.Q L.1)) = x 0 ^ 2 / (2 * q) := by
    rw [div_pow, hC]
    field_simp
  rw [normalizedSlow_coordinates]
  refine ⟨div_nonneg hR (rpow_pos_of_pos hQ _).le, div_nonneg hT hQ.le,
    q / ChartScales.Q L.1, hqn, hA, ?_⟩
  simpa only [hB] using hX

/-! ## One target-direction parameter, with uniform mixed-point slack -/

noncomputable def targetRatio (F : ℝ) (g T : Plane) : ℝ :=
  |c0 F g * ⟪T, transverseDirection g⟫_ℝ / ⟪T, normalDirection g⟫_ℝ|

/-- `T` is a continuous target direction, including at zero-amplitude edges. -/
structure TargetCone (F : ℝ) (g T : Plane) : Prop where
  inward : ⟪T, normalDirection g⟫_ℝ < 0
  ratio_lt_one : targetRatio F g T < 1

noncomputable def slopeRatio (u : ℝ) : ℝ := u / sqrt (1 + u ^ 2)

theorem exists_slopeRatio_gt {r} (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ u, 0 < u ∧ r < slopeRatio u := by
  have hsq : 0 < 1 - r ^ 2 := by nlinarith
  let u := (sqrt (1 - r ^ 2))⁻¹
  have hu : 0 < u := inv_pos.2 (sqrt_pos.2 hsq)
  have hp : u ^ 2 * (1 - r ^ 2) = 1 := by
    dsimp [u]
    rw [inv_pow, sq_sqrt hsq.le, inv_mul_cancel₀ hsq.ne']
  have hA : (r * sqrt (1 + u ^ 2)) ^ 2 < u ^ 2 := by
    rw [mul_pow, sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    linarith
  refine ⟨u, hu, (lt_div_iff₀ (sqrt_pos.2 (by positivity) : 0 < sqrt (1 + u ^ 2))).2 ?_⟩
  by_contra! hn
  have hB := pow_le_pow_left₀ hu.le hn 2
  linarith

theorem slopeRatio_lt_one u : slopeRatio u < 1 := by
  apply (div_lt_one (sqrt_pos.2 (by positivity) : 0 < sqrt (1 + u ^ 2))).2
  have hs := sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)
  nlinarith [sqrt_nonneg (1 + u ^ 2)]

theorem targetRatio_continuousOn {K} {F} {g T : Slow → Plane}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hT : ContinuousOn T K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q))
    (ht : ∀ q ∈ K, TargetCone (F q) (g q) (T q)) :
    ContinuousOn (fun q => targetRatio (F q) (g q) (T q)) K := by
  have hn := normalDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)
  have hk := transverseDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)
  exact (((c0_continuousOn hF hg hc).mul (hT.inner hk)).div (hT.inner hn)
    (fun q hq => (ht q hq).inward.ne)).abs

theorem compact_target_choice {K} (hK : IsCompact K)
    {F} {g T : Slow → Plane}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hT : ContinuousOn T K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q))
    (ht : ∀ q ∈ K, TargetCone (F q) (g q) (T q)) :
    ∃ u η, 0 < u ∧ 0 < η ∧ ∀ q ∈ K,
      ⟪T q, normalDirection (g q)⟫_ℝ ≤ -η ∧
      targetRatio (F q) (g q) (T q) + η ≤ slopeRatio u := by
  have hn := normalDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)
  obtain ⟨d, hd, hdb⟩ := IsCompact.exists_forall_le' hK (hT.inner hn).fun_neg
    (fun q hq => neg_pos.2 (ht q hq).inward)
  obtain ⟨e, he, heb⟩ := IsCompact.exists_forall_le' hK
    (continuousOn_const.fun_sub (targetRatio_continuousOn hF hg hT hc ht))
    (fun q hq => sub_pos.2 (ht q hq).ratio_lt_one)
  let r := 1 - min e (1 / 2)
  have hr : 0 ≤ r := by dsimp [r]; linarith [min_le_right e (1 / 2 : ℝ)]
  have hr1 : r < 1 := by dsimp [r]; linarith [lt_min he (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨u, hu, hur⟩ := exists_slopeRatio_gt hr hr1
  let η := min d ((slopeRatio u - r) / 2)
  have hη : 0 < η := lt_min hd (half_pos (sub_pos.2 hur))
  refine ⟨u, η, hu, hη, fun q hq => ?_⟩
  have hηd : η ≤ d := min_le_left _ _
  have hηr : η ≤ (slopeRatio u - r) / 2 := min_le_right _ _
  have hA : targetRatio (F q) (g q) (T q) ≤ r := by grind [min_le_left]
  refine ⟨by linarith [hdb q hq], ?_⟩
  calc
    targetRatio (F q) (g q) (T q) + η ≤ r + (slopeRatio u - r) / 2 :=
      add_le_add hA hηr
    _ ≤ r + (slopeRatio u - r) :=
      add_le_add_right (half_le_self (sub_pos.2 hur).le) r
    _ = slopeRatio u := by ring

/-- A continuous positive diagonal on a compact set stays positive at
nearby pairs, with one distance independent of the base point. -/
theorem compact_diagonal_positive {K} (hK : IsCompact K)
    {f : Slow × Slow → ℝ} (hf : ContinuousOn f (K ×ˢ K))
    (hpos : ∀ q ∈ K, 0 < f (q, q)) :
    ∃ δ, 0 < δ ∧ ∀ q₀ ∈ K, ∀ q ∈ K, dist q q₀ < δ → 0 < f (q₀, q) := by
  have hd : ContinuousOn (fun q => f (q, q)) K :=
    hf.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hq => ⟨hq, hq⟩)
  obtain ⟨m, hm, hmb⟩ := IsCompact.exists_forall_le' hK hd hpos
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hK).uniformContinuousOn_of_continuous hf)
    (m / 2) (half_pos hm)
  refine ⟨δ, hδ, fun q₀ h₀ q hq hA => ?_⟩
  have hp : dist (q₀, q) (q₀, q₀) < δ := by aesop
  have hh := hb (q₀, q) ⟨h₀, hq⟩ (q₀, q₀) ⟨h₀, h₀⟩ hp
  rw [dist_eq] at hh
  have hlo := (abs_lt.1 hh).1
  linarith [hmb q₀ h₀]

theorem compact_mixed_target {K} (hK : IsCompact K)
    {F} {g T : Slow → Plane}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hT : ContinuousOn T K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q))
    (ht : ∀ q ∈ K, TargetCone (F q) (g q) (T q)) :
    ∃ u δ, 0 < u ∧ 0 < δ ∧ ∀ q₀ ∈ K, ∀ q ∈ K, dist q q₀ < δ →
      ⟪T q, normalDirection (g q₀)⟫_ℝ < 0 ∧
      |c0 (F q₀) (g q₀) * ⟪T q, transverseDirection (g q₀)⟫_ℝ /
        ⟪T q, normalDirection (g q₀)⟫_ℝ| < slopeRatio u := by
  obtain ⟨u, η, hu, hη, hb⟩ := compact_target_choice hK hF hg hT hc ht
  have hn : ContinuousOn (fun z => normalDirection (g z.1)) (K ×ˢ K) :=
    (normalDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)).comp
    continuous_fst.continuousOn (fun _ hq => hq.1)
  have hk : ContinuousOn (fun z => transverseDirection (g z.1)) (K ×ˢ K) :=
    (transverseDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)).comp
    continuous_fst.continuousOn (fun _ hq => hq.1)
  have hc0 : ContinuousOn (fun z => c0 (F z.1) (g z.1)) (K ×ˢ K) :=
    (c0_continuousOn hF hg hc).comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have ht' : ContinuousOn (fun z => T z.2) (K ×ˢ K) :=
    hT.comp continuous_snd.continuousOn (fun _ hq => hq.2)
  let a : Slow × Slow → ℝ := fun z => -⟪T z.2, normalDirection (g z.1)⟫_ℝ
  let b : Slow × Slow → ℝ := fun z => slopeRatio u * a z -
    |c0 (F z.1) (g z.1) * ⟪T z.2, transverseDirection (g z.1)⟫_ℝ|
  have ha : ContinuousOn a (K ×ˢ K) := (ht'.inner hn).neg
  have hb' : ContinuousOn b (K ×ˢ K) :=
    (continuousOn_const.mul ha).sub (hc0.mul (ht'.inner hk)).abs
  obtain ⟨δa, hδa, hpa⟩ := compact_diagonal_positive hK ha
    (fun q hq => neg_pos.2 (ht q hq).inward)
  have hbp : ∀ q ∈ K, 0 < b (q, q) := by
    intro q hq
    have hA : targetRatio (F q) (g q) (T q) < slopeRatio u := by linarith [(hb q hq).2]
    rw [targetRatio, abs_div, abs_of_neg (ht q hq).inward] at hA
    exact sub_pos.2 ((div_lt_iff₀ (neg_pos.2 (ht q hq).inward)).1 hA)
  obtain ⟨δb, hδb, hpb⟩ := compact_diagonal_positive hK hb' hbp
  refine ⟨u, min δa δb, hu, lt_min hδa hδb, fun q₀ h₀ q hq hC => ?_⟩
  have hB : ⟪T q, normalDirection (g q₀)⟫_ℝ < 0 :=
    neg_pos.1 (hpa q₀ h₀ q hq (hC.trans_le (min_le_left _ _)))
  refine ⟨hB, ?_⟩
  rw [abs_div, abs_of_neg hB]
  apply (div_lt_iff₀ (neg_pos.2 hB)).2
  exact sub_pos.1 (hpb q₀ h₀ q hq (hC.trans_le (min_le_right _ _)))

/-- The mixed-point cone has a positive numerical margin independent of
both points. The single selected `u` is strictly above the supremum. -/
theorem compact_mixed_target_margin {K} (hK : IsCompact K)
    {F} {g T : Slow → Plane}
    (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hT : ContinuousOn T K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) (g q))
    (ht : ∀ q ∈ K, TargetCone (F q) (g q) (T q)) :
    ∃ u η δ, 0 < u ∧ 0 < η ∧ 0 < δ ∧ ∀ q₀ ∈ K, ∀ q ∈ K, dist q q₀ < δ →
      ⟪T q, normalDirection (g q₀)⟫_ℝ ≤ -η ∧
      |c0 (F q₀) (g q₀) * ⟪T q, transverseDirection (g q₀)⟫_ℝ /
        ⟪T q, normalDirection (g q₀)⟫_ℝ| + η ≤ slopeRatio u := by
  obtain ⟨u₀, δ₀, hu₀, hδ₀, hD⟩ := compact_mixed_target hK hF hg hT hc ht
  have hr₀ : 0 ≤ slopeRatio u₀ := div_nonneg hu₀.le (sqrt_nonneg _)
  obtain ⟨u, hu, hA⟩ := exists_slopeRatio_gt hr₀ (slopeRatio_lt_one u₀)
  have hn₀ := normalDirection_continuousOn hg (fun q hq => (hc q hq).shear_ne_zero)
  obtain ⟨m, hm, hmb⟩ := IsCompact.exists_forall_le' hK (hT.inner hn₀).fun_neg
    (fun q hq => neg_pos.2 (ht q hq).inward)
  have hn : ContinuousOn (fun z => normalDirection (g z.1)) (K ×ˢ K) :=
    hn₀.comp continuous_fst.continuousOn (fun _ hq => hq.1)
  have hT' : ContinuousOn (fun z => T z.2) (K ×ˢ K) :=
    hT.comp continuous_snd.continuousOn (fun _ hq => hq.2)
  have hE : ContinuousOn (fun z =>
      -⟪T z.2, normalDirection (g z.1)⟫_ℝ - m / 2) (K ×ˢ K) :=
    (hT'.inner hn).neg.sub continuousOn_const
  obtain ⟨δ₁, hδ₁, hG⟩ := compact_diagonal_positive hK hE
    (fun q hq => by dsimp; linarith [hmb q hq])
  let η := min (m / 2) ((slopeRatio u - slopeRatio u₀) / 2)
  have hη : 0 < η := lt_min (half_pos hm) (half_pos (sub_pos.2 hA))
  refine ⟨u, η, min δ₀ δ₁, hu, hη, lt_min hδ₀ hδ₁, fun q₀ h₀ q hq hd => ?_⟩
  have hB := hG q₀ h₀ q hq (hd.trans_le (min_le_right _ _))
  have hC := (hD q₀ h₀ q hq (hd.trans_le (min_le_left _ _))).2
  have hηm : η ≤ m / 2 := min_le_left _ _
  have hηgap : η ≤ (slopeRatio u - slopeRatio u₀) / 2 := min_le_right _ _
  refine ⟨by dsimp at hB; linarith, ?_⟩
  calc
    _ ≤ slopeRatio u₀ + (slopeRatio u - slopeRatio u₀) / 2 := add_le_add hC.le hηgap
    _ ≤ slopeRatio u₀ + (slopeRatio u - slopeRatio u₀) :=
      add_le_add_right (half_le_self (sub_pos.2 hA).le) _
    _ = slopeRatio u := by ring

theorem TargetCone.pos_smul {F} {g T} (h : TargetCone F g T)
    {a : ℝ} (ha : 0 < a) : TargetCone F g (a • T) := by
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg ha h.inward
  · rw [(fun {a : ℝ} (ha : a ≠ 0) ↦ show targetRatio F g (a • T) = targetRatio F g T by
      unfold targetRatio
      rw [real_inner_smul_left, real_inner_smul_left]
      congr 1
      rw [show c0 F g * (a * ⟪T, transverseDirection g⟫_ℝ) =
        a * (c0 F g * ⟪T, transverseDirection g⟫_ℝ) by ring]
      exact mul_div_mul_left _ _ ha) ha.ne']
    exact h.ratio_lt_one

end NavierStokes.PrimaryRepresentatives
