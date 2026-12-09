module

public import NavierStokes.PhysicalClassBounds
public import NavierStokes.VariableGaugeMean
public import NavierStokes.PrimaryCopyBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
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
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import NavierStokes.FlatZeroExtension
open Real

@[expose] public section

/-!
# Smooth zero extension across both moving radial edges

The raw coefficient is used only inside the annulus. Gaussian bounds on
its actual full derivative tensors prove that its literal zero extension
has all derivatives zero on both moving boundary hypersurfaces.
-/

noncomputable section

namespace NavierStokes.WaveEdgeExtension

open Set Filter Function PrimaryCopyBounds
open scoped Topology ContDiff

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def window (ρ : D → ℝ) (a b : ℝ) : Set D :=
  {x | a < ρ x ∧ ρ x < b}

noncomputable def windowDomain (Ω : Set D) (ρ : D → ℝ) (a b : ℝ) : Set D :=
  Ω ∩ window ρ a b

noncomputable def extension (ρ : D → ℝ) (a b : ℝ) (f : D → E) (x : D) : E :=
  by classical exact if x ∈ window ρ a b then f x else 0

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem extension_inside ρ a b (f : D → E) {x}
    (hx : x ∈ window ρ a b) : extension ρ a b f x = f x := by classical exact ite_eq_left hx

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem extension_outside ρ a b (f : D → E) {x}
    (hx : x ∉ window ρ a b) : extension ρ a b f x = 0 := by classical exact ite_eq_right hx

omit [NormedSpace ℝ D] in
theorem windowDomain_open {Ω} (hΩ : IsOpen Ω) {ρ : D → ℝ}
    (hρ : ContinuousOn ρ Ω) a b : IsOpen (windowDomain Ω ρ a b) := by
  apply isOpen_iff_mem_nhds.2
  intro x hx
  exact inter_mem (hΩ.mem_nhds hx.1)
    ((hρ x hx.1).continuousAt (hΩ.mem_nhds hx.1) (isOpen_Ioo.mem_nhds hx.2))

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem extension_germ_inside {ρ} a b (f : D → E) {x}
    (hρ : ContinuousAt ρ x) (hx : x ∈ window ρ a b) :
    extension ρ a b f =ᶠ[𝓝 x] f := by
  filter_upwards [hρ (isOpen_Ioo.mem_nhds hx)] with y hy
  exact extension_inside ρ a b f hy

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem extension_germ_left {ρ} a b (f : D → E) {x}
    (hρ : ContinuousAt ρ x) (hx : ρ x < a) :
    extension ρ a b f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hρ (Iio_mem_nhds hx)] with y hy
  exact extension_outside ρ a b f ((not_lt_of_ge hy.le) ·.1)

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem extension_germ_right {ρ} a b (f : D → E) {x}
    (hρ : ContinuousAt ρ x) (hx : b < ρ x) :
    extension ρ a b f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hρ (Ioi_mem_nhds hx)] with y hy
  exact extension_outside ρ a b f ((not_lt_of_ge hy.le) ·.2)

/-- A local bound on actual tensors from the interior side of an edge. -/
def EdgeControl (ρ : D → ℝ) (a b : ℝ) (d : D → ℝ) (c : ℝ)
    (g : D → E) (x : D) : Prop :=
  ∃ C, 0 ≤ C ∧ ∃ N, ∀ᶠ y in 𝓝 x, y ∈ window ρ a b →
    0 < d y ∧ ‖g y‖ ≤ C * FlatCutoff.edge c (d y) / (d y) ^ N

/-- A smooth defining function may replace the straight edge coordinate.
Its actual derivative controls its distance by ambient distance. -/
theorem hasFDerivAt_extension_boundary {ρ d} {a b c}
    {g} {x} (hc : 0 < c) (hx : x ∉ window ρ a b)
    (hd : DifferentiableAt ℝ d x) (hdx : d x = 0)
    (hB : EdgeControl ρ a b d c g x) :
    HasFDerivAt (extension ρ a b g) (0 : D →L[ℝ] E) x := by
  obtain ⟨C, hC, N, hA⟩ := hB
  obtain ⟨K, hK, hF⟩ := hd.isBigO_sub.exists_pos
  rw [hasFDerivAt_iff_isLittleO]
  simp [extension_outside ρ a b g hx, _root_.zero_apply, sub_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hE : ∀ᶠ y in 𝓝 x, C * FlatCutoff.edge c (d y) / (d y) ^ (N + 1) < ε / K :=
    ((show Tendsto (fun t => C * FlatCutoff.edge c t / t ^ (N + 1))
      (𝓝 0) (𝓝 0) by
        simpa [mul_zero, mul_div_assoc] using
          (FlatZeroExtension.edge_div_pow_tendsto_zero hc (N + 1)).const_mul C).comp (show Tendsto d (𝓝 x) (𝓝 0) by simpa [ContinuousAt, hdx] using hd.continuousAt)).eventually (Iio_mem_nhds (div_pos hε hK))
  filter_upwards [hA, (show ∀ᶠ y in 𝓝 x, ‖d y‖ ≤ K * ‖y - x‖ by simpa [hdx, sub_zero] using hF.bound), hE] with y hy hdy hsy
  by_cases hi : y ∈ window ρ a b
  · rw [extension_inside ρ a b g hi]
    obtain ⟨hD, hgb⟩ := hy hi
    calc
      _ ≤ C * FlatCutoff.edge c (d y) / (d y) ^ N := hgb
      _ ≤ (ε / K) * d y := (show C * FlatCutoff.edge c (d y) / (d y) ^ N ≤ (ε / K) * d y by
          apply (div_le_iff₀ hD).1
          simpa [div_div, pow_succ] using hsy.le)
      _ ≤ (ε / K) * (K * ‖y - x‖) := mul_le_mul_of_nonneg_left (show d y ≤ K * ‖y - x‖ by simpa [norm_eq_abs, abs_of_pos hD] using hdy) (div_pos hε hK).le
      _ = ε * ‖y - x‖ := by field_simp
  · rw [extension_outside ρ a b g hi, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)

noncomputable def logCoordinate (ρ : D → ℝ) (a : ℝ) (x : D) : ℝ :=
  WeightedRadialPrimitive.logPosition a (ρ x)

theorem logCoordinate_differentiableAt {ρ} {a} (ha : 0 < a) {x : D}
    (hρ : DifferentiableAt ℝ ρ x) (hx : 0 < ρ x) :
    DifferentiableAt ℝ (logCoordinate ρ a) x := by
  change DifferentiableAt ℝ (fun y => log (ρ y / a)) x
  exact (show DifferentiableAt ℝ (ρ · / a) x by simpa [div_eq_mul_inv] using hρ.mul_const a⁻¹).log (div_ne_zero hx.ne' ha.ne')

def BoundaryControls (Ω : Set D) (ρ : D → ℝ) (a b cL cR : ℝ) (f : D → E) : Prop :=
  (∀ n x, x ∈ Ω → ρ x = a →
    EdgeControl ρ a b (logCoordinate ρ a) cL (iteratedFDeriv ℝ n f) x) ∧
  (∀ n x, x ∈ Ω → ρ x = b →
    EdgeControl ρ a b (WeightedRadialPrimitive.logLength a b - logCoordinate ρ a ·)
      cR (iteratedFDeriv ℝ n f) x)

noncomputable def extendedJets (ρ : D → ℝ) (a b : ℝ) (f : D → E) (x : D) :
    FormalMultilinearSeries ℝ D E := fun n => extension ρ a b (iteratedFDeriv ℝ n f) x

theorem tensor_hasFDerivAt {f : D → E} {x} (hf : ContDiffAt ℝ ∞ f x) n :
    HasFDerivAt (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ (n + 1) f x).curryLeft x := by
  have hd := ((hf.iteratedFDeriv_right (by exact_mod_cast (le_top : 1 + (n : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n f) x).differentiableAt (by simp)).hasFDerivAt
  simp [fderiv_iteratedFDeriv] at hd
  exact hd

theorem extendedJets_hasFDerivAt {Ω} (hΩ : IsOpen Ω) {ρ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f)
    n {x} (hx : x ∈ Ω) :
    HasFDerivAt (extendedJets ρ a b f · n)
      (extendedJets ρ a b f x (n + 1)).curryLeft x := by
  have hρc := (hρ.contDiffAt (hΩ.mem_nhds hx)).continuousAt
  have hρd := (hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  change HasFDerivAt (extension ρ a b (iteratedFDeriv ℝ n f))
    (extension ρ a b (iteratedFDeriv ℝ (n + 1) f) x).curryLeft x
  have hA : (0 : D[×(n + 1)]→L[ℝ] E).curryLeft = 0 := by aesop
  rcases lt_trichotomy (ρ x) a with hD | heq | hD
  · have hn : x ∉ window ρ a b := fun h => (not_lt_of_ge hD.le) h.1
    rw [extension_outside ρ a b _ hn, hA]
    simpa using (hasFDerivAt_const (0 : D[×n]→L[ℝ] E) x).congr_of_eventuallyEq
      (extension_germ_left a b _ hρc hD)
  · have hn : x ∉ window ρ a b := by simp [window, mem_ofPred_eq, heq, lt_self_iff_false, false_and, not_false_eq_true]
    rw [extension_outside ρ a b _ hn, hA]
    simpa using hasFDerivAt_extension_boundary hcL hn (logCoordinate_differentiableAt ha hρd (by simpa [heq] using ha)) (show logCoordinate ρ a x = 0 by simp [logCoordinate, WeightedRadialPrimitive.logPosition, heq, div_self ha.ne', log_one]) (hB.1 n x hx heq)
  · rcases lt_trichotomy (ρ x) b with hC | heq | hC
    · have hin : x ∈ window ρ a b := ⟨hD, hC⟩
      rw [extension_inside ρ a b _ hin]
      exact (tensor_hasFDerivAt
          (hf.contDiffAt ((windowDomain_open hΩ hρ.continuousOn a b).mem_nhds ⟨hx, hin⟩)) n).congr_of_eventuallyEq (extension_germ_inside a b _ hρc hin)
    · have hn : x ∉ window ρ a b := fun h => by simpa [heq, lt_self_iff_false] using h.2
      rw [extension_outside ρ a b _ hn, hA]
      simpa using hasFDerivAt_extension_boundary hcR hn ((differentiableAt_const _).sub (logCoordinate_differentiableAt ha hρd (by simpa [heq] using ha.trans hab)))
        (show WeightedRadialPrimitive.logLength a b - logCoordinate ρ a x = 0 by
            simp [logCoordinate, heq, WeightedRadialPrimitive.logPosition,
              WeightedRadialPrimitive.logLength, sub_self]) (hB.2 n x hx heq)
    · have hn : x ∉ window ρ a b := fun h => (not_lt_of_ge hC.le) h.2
      rw [extension_outside ρ a b _ hn, hA]
      simpa using (hasFDerivAt_const (0 : D[×n]→L[ℝ] E) x).congr_of_eventuallyEq
        (extension_germ_right a b _ hρc hC)

theorem hasFTaylorSeriesUpToOn_extension {Ω} (hΩ : IsOpen Ω) {ρ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) :
    HasFTaylorSeriesUpToOn ∞ (extension ρ a b f) (extendedJets ρ a b f) Ω := by
  constructor
  · intro x hx
    by_cases hi : x ∈ window ρ a b
    · simp only [extendedJets, extension, ite_eq_left hi]
      rfl
    · simp only [extendedJets, extension, ite_eq_right hi]
      rfl
  · intro n _ x hx
    exact (extendedJets_hasFDerivAt hΩ hρ ha hab hcL hcR hf hB n hx).hasFDerivWithinAt
  · intro n _ x hx
    apply (extendedJets_hasFDerivAt hΩ hρ ha hab hcL hcR hf hB n hx).continuousAt.continuousWithinAt

theorem extension_contDiffOn {Ω} (hΩ : IsOpen Ω) {ρ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) :
    ContDiffOn ℝ ∞ (extension ρ a b f) Ω :=
  (hasFTaylorSeriesUpToOn_extension hΩ hρ ha hab hcL hcR hf hB).contDiffOn

theorem iteratedFDeriv_extension {Ω} (hΩ : IsOpen Ω) {ρ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) n {x} (hx : x ∈ Ω) :
    iteratedFDeriv ℝ n (extension ρ a b f) x = extension ρ a b (iteratedFDeriv ℝ n f) x := by
  have he := ((hasFTaylorSeriesUpToOn_extension hΩ hρ ha hab hcL hcR hf hB).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le hΩ.uniqueDiffOn hx).symm
  rwa [iteratedFDerivWithin_of_isOpen n hΩ hx] at he

theorem iteratedFDeriv_extension_edge {Ω} (hΩ : IsOpen Ω) {ρ}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) {a b cL cR} (ha : 0 < a) (hab : a < b)
    (hcL : 0 < cL) (hcR : 0 < cR) {f : D → E}
    (hf : ContDiffOn ℝ ∞ f (windowDomain Ω ρ a b))
    (hB : BoundaryControls Ω ρ a b cL cR f) n {x} (hx : x ∈ Ω)
    (hedge : ρ x = a ∨ ρ x = b) :
    iteratedFDeriv ℝ n (extension ρ a b f) x = 0 := by
  rw [iteratedFDeriv_extension hΩ hρ ha hab hcL hcR hf hB n hx]
  apply extension_outside
  rcases hedge with hl | hr <;> intro h
  · exact (not_lt_of_ge hl.le) h.1
  · exact (not_lt_of_ge hr.ge) h.2

/-! ## Explicit two-edge Gaussian bounds -/

theorem sqrt_zeta {L t} (ht : t ∈ Ioo 0 L) cL cR :
    sqrt (WeightedRadialPrimitive.zeta cL cR L t) =
      WeightedRadialPrimitive.zeta (cL / 2) (cR / 2) L t := by
  rw [sqrt_eq_rpow, PhysicalClassBounds.zeta_rpow ht]
  congr 1 <;> ring

theorem half_weight_left {cL cR L t} (hcR : 0 ≤ cR) (ht : 0 < t)
    (ht1 : t ≤ 1) (htL : t ≤ L / 2) m :
    (max 1 (WeightedRadialPrimitive.delta L t)⁻¹) ^ m *
        sqrt (WeightedRadialPrimitive.zeta cL cR L t) ≤
      FlatCutoff.edge (cL / 2) t / t ^ m := by
  rw [(show WeightedRadialPrimitive.delta L t = t by rw [WeightedRadialPrimitive.delta_left_half htL, min_eq_right ht1]), max_eq_right ((one_le_inv₀ ht).2 ht1 : 1 ≤ t⁻¹), sqrt_zeta (⟨ht, by linarith⟩ : t ∈ Ioo 0 L)]
  calc
    _ ≤ (t⁻¹) ^ m * FlatCutoff.edge (cL / 2) t :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (FlatCutoff.edge_nonneg _ _)
          (WeightedRadialPrimitive.edge_le_one (div_nonneg hcR (by norm_num)) _) : WeightedRadialPrimitive.zeta (cL / 2) (cR / 2) L t ≤ FlatCutoff.edge (cL / 2) t) (pow_nonneg (inv_nonneg.2 ht.le) _)
    _ = _ := by simp [inv_pow, div_eq_mul_inv, mul_comm]

noncomputable def flatWeight (ρ : D → ℝ) (a b cL cR : ℝ) (x : D) : ℝ :=
  WeightedRadialPrimitive.zeta cL cR (WeightedRadialPrimitive.logLength a b) (logCoordinate ρ a x)

noncomputable def edgeGrowth (ρ : D → ℝ) (a b : ℝ) (x : D) : ℝ :=
  max 1 (WeightedRadialPrimitive.delta (WeightedRadialPrimitive.logLength a b) (logCoordinate ρ a x))⁻¹

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem edgeGrowth_one_le ρ a b (x : D) : 1 ≤ edgeGrowth ρ a b x :=
  le_max_left _ _

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem edgeControl_of_factor {ρ d H P : D → ℝ} {a b c C}
    {g : D → E} {x} {N} (hC : 0 ≤ C) (hP : ContinuousAt P x)
    (hH : ∀ y, 0 ≤ H y)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ window ρ a b → ‖g y‖ ≤ C * H y * P y)
    (hh : ∀ᶠ y in 𝓝 x, y ∈ window ρ a b →
      0 < d y ∧ H y ≤ FlatCutoff.edge c (d y) / (d y) ^ N) :
    EdgeControl ρ a b d c g x := by
  let M := |P x| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C * M, mul_nonneg hC hM, N, ?_⟩
  filter_upwards [hb, hh, ((hP.eventually (Iio_mem_nhds (show P x < M by dsimp [M]; linarith [le_abs_self (P x)])) : ∀ᶠ y in 𝓝 x, P y < M).mono (fun _ hy => hy.le) : ∀ᶠ y in 𝓝 x, P y ≤ M)] with y hby hhy hpy
  intro hi
  refine ⟨(hhy hi).1, ?_⟩
  calc
    _ ≤ C * H y * P y := hby hi
    _ ≤ C * H y * M := mul_le_mul_of_nonneg_left hpy (mul_nonneg hC (hH y))
    _ = (C * M) * H y := by ring
    _ ≤ (C * M) * (FlatCutoff.edge c (d y) / (d y) ^ N) :=
      mul_le_mul_of_nonneg_left (hhy hi).2 (mul_nonneg hC hM)
    _ = _ := by rw [mul_div_assoc]

/-- The actual square-root two-edge weight supplies both boundary controls.
The envelope only needs to be continuous near the boundary, where its local
bound is absorbed into the constant. -/
theorem boundaryControls_of_majorants {Ω} (hΩ : IsOpen Ω) {ρ P}
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hP : ContinuousOn P Ω)
    {a b cL cR} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    {f : D → E}
    (hb : ∀ m, ∃ C, 0 ≤ C ∧ ∃ N, ∀ y ∈ windowDomain Ω ρ a b,
      ‖iteratedFDeriv ℝ m f y‖ ≤ C * edgeGrowth ρ a b y ^ N *
        sqrt (flatWeight ρ a b cL cR y) * P y) :
    BoundaryControls Ω ρ a b (cL / 2) (cR / 2) f := by
  have hL := WeightedRadialPrimitive.logLength_pos ha hab
  constructor
  · intro m x hx hxa
    obtain ⟨C, hC, N, hB⟩ := hb m
    have hd := logCoordinate_differentiableAt ha
      ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (by simpa [hxa] using ha)
    have hA : logCoordinate ρ a x = 0 := by
      simp [logCoordinate, WeightedRadialPrimitive.logPosition, hxa, div_self ha.ne', log_one]
    apply edgeControl_of_factor (H := fun y => edgeGrowth ρ a b y ^ N *
      sqrt (flatWeight ρ a b cL cR y)) hC ((hP x hx).continuousAt (hΩ.mem_nhds hx))
    · intro y
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (edgeGrowth_one_le ρ a b y)) _)
        (sqrt_nonneg _)
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      intro hi
      simpa [mul_assoc] using hB y ⟨hy, hi⟩
    · have hD : ∀ᶠ y in 𝓝 x, logCoordinate ρ a y < 1 ∧
          logCoordinate ρ a y < WeightedRadialPrimitive.logLength a b / 2 :=
        (hd.continuousAt.eventually (Iio_mem_nhds (by simpa [hA] using zero_lt_one))).and
          (hd.continuousAt.eventually (Iio_mem_nhds (by simpa [hA] using half_pos hL)))
      filter_upwards [hD] with y hy
      intro hi
      have ht := WeightedRadialPrimitive.logPosition_mem ha hi
      refine ⟨ht.1, ?_⟩
      exact half_weight_left hcR.le ht.1 hy.1.le hy.2.le N
  · intro m x hx hxb
    obtain ⟨C, hC, N, hB⟩ := hb m
    have hd' := (differentiableAt_const (WeightedRadialPrimitive.logLength a b)).fun_sub (logCoordinate_differentiableAt ha
        ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (by simpa [hxb] using ha.trans hab))
    have hA : WeightedRadialPrimitive.logLength a b - logCoordinate ρ a x = 0 := by grind [logCoordinate, WeightedRadialPrimitive.logPosition, WeightedRadialPrimitive.logLength, sub_self]
    apply edgeControl_of_factor (H := fun y => edgeGrowth ρ a b y ^ N *
      sqrt (flatWeight ρ a b cL cR y)) hC ((hP x hx).continuousAt (hΩ.mem_nhds hx))
    · intro y
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (edgeGrowth_one_le ρ a b y)) _)
        (sqrt_nonneg _)
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      intro hi
      simpa [mul_assoc] using hB y ⟨hy, hi⟩
    · have hD : ∀ᶠ y in 𝓝 x, WeightedRadialPrimitive.logLength a b - logCoordinate ρ a y < 1 ∧
          WeightedRadialPrimitive.logLength a b - logCoordinate ρ a y <
            WeightedRadialPrimitive.logLength a b / 2 :=
        (hd'.continuousAt.eventually (Iio_mem_nhds (by simpa [hA] using zero_lt_one))).and
          (hd'.continuousAt.eventually (Iio_mem_nhds (by simpa [hA] using half_pos hL)))
      filter_upwards [hD] with y hy
      intro hi
      have ht := WeightedRadialPrimitive.logPosition_mem ha hi
      refine ⟨sub_pos.2 ht.2, ?_⟩
      exact (fun {cL cR L t : ℝ} (hcL : 0 ≤ cL) (ht : t < L)
      (ht1 : L - t ≤ 1) (htL : L / 2 ≤ t) m ↦ show (max 1 (WeightedRadialPrimitive.delta L t)⁻¹) ^ m *
          sqrt (WeightedRadialPrimitive.zeta cL cR L t) ≤
        FlatCutoff.edge (cR / 2) (L - t) / (L - t) ^ m by
          simpa [WeightedRadialPrimitive.delta, WeightedRadialPrimitive.zeta,
            sub_sub_cancel, min_comm (L - t) t, mul_comm] using (half_weight_left (cL := cR) (cR := cL) hcL (sub_pos.2 ht) ht1
                (show L - t ≤ L / 2 by linarith) m)) hcL.le ht.2 hy.1.le (by
        change WeightedRadialPrimitive.logLength a b / 2 ≤ logCoordinate ρ a y
        linarith [hy.2]) N

section NativeBounds

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

/-- Smooth zero extension of an actual native coefficient. No smoothness
of the raw coefficient is assumed outside the open moving annulus. -/
theorem NativeJets.moving_zero_extension {V} {Ω}
    (hΩ : IsOpen Ω) {ρ} (hρ : ContDiffOn ℝ ∞ ρ Ω)
    {a b cL cR} (ha : 0 < a) (hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    {A S : ι → ℝ} {P : ι → X → ℝ} {f : ι → X → E}
    (hf : NativeJets V (fun i x => A i * sqrt (flatWeight ρ a b cL cR x) * P i x) f)
    (hA : ∀ i, 0 ≤ A i) (hS : ∀ i, 1 ≤ S i)
    (hP : ∀ i, ContinuousOn (P i) Ω) (hP0 : ∀ i x, x ∈ Ω → 0 ≤ P i x)
    (hdom : ∀ i, windowDomain Ω ρ a b ⊆ V.carrier i)
    q (hG : ∀ i x, x ∈ windowDomain Ω ρ a b →
      V.growth i x ≤ S i * edgeGrowth ρ a b x ^ q) :
    ∀ i, ContDiffOn ℝ ∞ (extension ρ a b (f i)) Ω ∧
      (∀ n x, x ∈ Ω → iteratedFDeriv ℝ n (extension ρ a b (f i)) x =
        extension ρ a b (iteratedFDeriv ℝ n (f i)) x) ∧
      (∀ n x, x ∈ Ω → (ρ x = a ∨ ρ x = b) →
        iteratedFDeriv ℝ n (extension ρ a b (f i)) x = 0) := by
  intro i
  have hB := boundaryControls_of_majorants hΩ hρ (hP i) ha hab hcL hcR
    ((fun {V : JetDomain ι X} {Ω : Set X} {ρ : X → ℝ}
      {a b cL cR : ℝ} {A S : ι → ℝ} {P : ι → X → ℝ} {f : ι → X → E}
      (hf : NativeJets V (fun i x => A i * sqrt (flatWeight ρ a b cL cR x) * P i x) f)
      (hA : ∀ i, 0 ≤ A i) (hS : ∀ i, 1 ≤ S i)
      (hP : ∀ i x, x ∈ Ω → 0 ≤ P i x)
      (hdom : ∀ i, windowDomain Ω ρ a b ⊆ V.carrier i)
      q (hG : ∀ i x, x ∈ windowDomain Ω ρ a b →
        V.growth i x ≤ S i * edgeGrowth ρ a b x ^ q)
      i m ↦ show ∃ C, 0 ≤ C ∧ ∃ N, ∀ x ∈ windowDomain Ω ρ a b,
        ‖iteratedFDeriv ℝ m (f i) x‖ ≤
          C * edgeGrowth ρ a b x ^ N * sqrt (flatWeight ρ a b cL cR x) * P i x by
        obtain ⟨C, hC, p, hb⟩ := hf.bound m
        refine ⟨C * S i ^ p * A i, by have := hA i; have := hS i; positivity, q * p, ?_⟩
        intro x hx
        calc
          _ ≤ C * V.growth i x ^ p * (A i * sqrt (flatWeight ρ a b cL cR x) * P i x) :=
            hb i x (hdom i hx) m le_rfl
          _ ≤ C * (S i * edgeGrowth ρ a b x ^ q) ^ p *
              (A i * sqrt (flatWeight ρ a b cL cR x) * P i x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (zero_le_one.trans (V.one_le_growth i (hdom i hx))) (hG i x hx) p)
              (zero_le_one.trans hC)) (mul_nonneg (mul_nonneg (hA i) (sqrt_nonneg _)) (hP i x hx.1) : 0 ≤ A i * sqrt (flatWeight ρ a b cL cR x) * P i x)
          _ = _ := by rw [mul_pow, ← pow_mul]; ring) hf hA hS hP0 hdom q hG i)
  have hs := (hf.smooth i).mono (hdom i)
  exact ⟨extension_contDiffOn hΩ hρ ha hab (half_pos hcL) (half_pos hcR) hs hB,
    fun n x hx => iteratedFDeriv_extension hΩ hρ ha hab (half_pos hcL) (half_pos hcR) hs hB n hx,
    fun n x hx he => iteratedFDeriv_extension_edge hΩ hρ ha hab (half_pos hcL) (half_pos hcR) hs hB n hx he⟩

end NativeBounds

/-! ## The actual moving radial profile in native coordinates -/

abbrev NativePoint := PhaseCalculus.Slow × TorusInverse.Plane

noncomputable def nativeSlowDomain : Set NativePoint := {x | 0 < x.1.2.2}

noncomputable def nativeRadius (h : ℝ) (x : NativePoint) : ℝ :=
  PrimaryTargetBounds.profileRadius h x.1

theorem nativeSlowDomain_open : IsOpen nativeSlowDomain :=
  isOpen_lt continuous_const continuous_fst.snd.snd

theorem nativeRadius_eq_qLength h x :
    nativeRadius h x = x.1.1 / VariableGaugeMean.qLength (2 * h) (x.1.2.2, x.1.2.1) := by
  unfold nativeRadius PrimaryTargetBounds.profileRadius
  rw [BaseChartJets.normalizedCoordinates_eq]
  rfl

theorem nativeRadius_smooth {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ContDiffOn ℝ ∞ (nativeRadius h) nativeSlowDomain := by
  intro x hx
  have hq := BaseChartJets.normalizedCoordinates_q_pos hh hh1 hx
  exact (contDiffAt_fst.fst.div (((BaseChartJets.normalizedCoordinates_smoothAt hh hh1 hx).comp x contDiffAt_fst).fst.sqrt hq.ne') (sqrt_pos.2 hq).ne').contDiffWithinAt

noncomputable def nativeExtension {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) : NativePoint → E :=
  extension (nativeRadius F.data.h) (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) f

omit [NormedSpace ℝ E] in
theorem nativeExtension_inside {F} (W : NominalProfile.Witness F)
    (f : NativePoint → E) {x}
    (hx : nativeRadius F.data.h x ∈ Ioo (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)) :
    nativeExtension W f x = f x := extension_inside _ _ _ _ hx

omit [NormedSpace ℝ E] in
theorem nativeExtension_outside {F} (W : NominalProfile.Witness F)
    (f : NativePoint → E) {x}
    (hx : nativeRadius F.data.h x ∉ Ioo (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)) :
    nativeExtension W f x = 0 := extension_outside _ _ _ _ hx

/-- Direct adapter for the exact moving weight used by the primary and
signed constructions, in the native `(R,Z,T,u,v)` variable ordering. -/
theorem NativeJets.native_zero_extension {F} (W : NominalProfile.Witness F)
    {ι} {V} {A S : ι → ℝ}
    {P : ι → NativePoint → ℝ} {f : ι → NativePoint → E}
    (hf : NativeJets V (fun i x => A i * sqrt (PrimaryTargetBounds.movingWeight W x.1) * P i x) f)
    (hA : ∀ i, 0 ≤ A i) (hS : ∀ i, 1 ≤ S i)
    (hP : ∀ i, ContinuousOn (P i) nativeSlowDomain)
    (hP0 : ∀ i x, x ∈ nativeSlowDomain → 0 ≤ P i x)
    (hdom : ∀ i, windowDomain nativeSlowDomain (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) ⊆ V.carrier i)
    q (hG : ∀ i x, x ∈ windowDomain nativeSlowDomain (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) →
      V.growth i x ≤ S i * edgeGrowth (nativeRadius F.data.h)
        (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W) x ^ q) :
    ∀ i, ContDiffOn ℝ ∞ (nativeExtension W (f i)) nativeSlowDomain ∧
      (∀ n x, x ∈ nativeSlowDomain → iteratedFDeriv ℝ n (nativeExtension W (f i)) x =
        nativeExtension W (iteratedFDeriv ℝ n (f i)) x) ∧
      (∀ n x, x ∈ nativeSlowDomain →
        (nativeRadius F.data.h x = PrimaryTargetBounds.leftRadius W ∨
          nativeRadius F.data.h x = PrimaryTargetBounds.rightRadius W) →
        iteratedFDeriv ℝ n (nativeExtension W (f i)) x = 0) := NativeJets.moving_zero_extension nativeSlowDomain_open (nativeRadius_smooth F.data.h_pos F.data.h_lt_half)
    (PrimaryTargetBounds.leftRadius_pos W) (PrimaryTargetBounds.radii_ordered W)
    (div_pos (FinalSlowBase.edgeExponent_pos W) (by norm_num)) (by norm_num)
    (hf : NativeJets V (fun i x => A i * Real.sqrt (flatWeight (nativeRadius F.data.h)
      (PrimaryTargetBounds.leftRadius W) (PrimaryTargetBounds.rightRadius W)
      (FinalSlowBase.edgeExponent W / 4) 1 x) * P i x) f) hA hS hP hP0 hdom q hG

/-! ## Exact comparison with the inner-coordinate edge distance -/

/-- Regularity of the literal native extension, including its exact
full-tensor values at both moving edges. -/
structure NativeRegularity {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (f : NativePoint → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (nativeExtension W f) nativeSlowDomain
  jets : ∀ n x, x ∈ nativeSlowDomain →
    iteratedFDeriv ℝ n (nativeExtension W f) x = nativeExtension W (iteratedFDeriv ℝ n f) x
  edge : ∀ n x, x ∈ nativeSlowDomain →
    (nativeRadius F.data.h x = PrimaryTargetBounds.leftRadius W ∨
      nativeRadius F.data.h x = PrimaryTargetBounds.rightRadius W) →
    iteratedFDeriv ℝ n (nativeExtension W f) x = 0

/-! ## The constructed primary pulse and its actual envelope -/

theorem pulseEnvelope_continuousOn {ι} {U : PhaseJetBounds.Domain ι PhaseCalculus.Slow}
    (F : Fin 2 → PrimaryPulseBounds.PhaseConstruction U)
    χ
    (hχ : ∀ i, ContinuousOn (fun x => (χ i x).2) nativeSlowDomain) j i :
    ContinuousOn (pulseEnvelope F χ j i) nativeSlowDomain := (continuous_iff_continuousAt.2 (fun t => (PrimaryPulseBounds.referenceP_hasDerivAt _ _ _ t).continuousAt) : Continuous (PrimaryPulseBounds.referenceP ((F j).lam i) ((F j).u i) ((F j).L i))).comp_continuousOn (continuousOn_const.mul (hχ i))

/-! ## Localization before radial extension -/

section ZeroGermCover

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

end ZeroGermCover

/-! ## The same extension in the mean-field variable ordering -/

end NavierStokes.WaveEdgeExtension
