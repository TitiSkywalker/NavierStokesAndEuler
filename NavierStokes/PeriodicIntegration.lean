module

public import NavierStokes.ProblemStatement
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.OuterMeasure.AE
open Metric

@[expose] public section

/-!
# Integration of periodic fields on the unit cube

The integral is product Lebesgue measure in the usual three coordinates, pulled
back along the standard continuous linear equivalence to Euclidean space.
Integration by parts is derived from Mathlib's proved box divergence theorem.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology

namespace NavierStokes.PeriodicIntegration
open scoped BigOperators ContDiff Topology

open ProblemStatement

abbrev Coords := Fin 3 → ℝ

def toSpace : Coords ≃L[ℝ] Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm

def cube : Set Coords := Icc 0 1

def cubeMeasure : Measure Coords := volume.restrict cube

instance : IsFiniteMeasure cubeMeasure := by
  change IsFiniteMeasure (volume.restrict (Icc (0 : Coords) 1))
  exact isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne

def cubeIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) : E := ∫ y, f (toSpace y) ∂cubeMeasure

def UnitPeriods {E : Type*} (f : Space → E) : Prop :=
  ∀ x i, f (x + coordinateVector i) = f x

def spatialPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : Space → E) (x : Space) : E :=
  fderiv ℝ f x (coordinateVector i)

@[simp] theorem toSpace_apply y i : toSpace y i = y i := rfl

@[simp] theorem toSpace_single i :
    toSpace (Pi.single i 1) = coordinateVector i := rfl

theorem continuous_partial {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ 1 f) i : Continuous (spatialPartial i f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem integrable_cube {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Continuous f) : Integrable (fun y => f (toSpace y)) cubeMeasure :=
  (hf.comp toSpace.continuous).integrableOn_Icc

@[simp] theorem cubeIntegral_zero : cubeIntegral (fun _ => (0 : ℝ)) = 0 := by
  simp [cubeIntegral]

theorem cubeIntegral_add {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIntegral (fun x => f x + g x) = cubeIntegral f + cubeIntegral g := integral_add (integrable_cube hf) (integrable_cube hg)

theorem cubeIntegral_sub {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cubeIntegral (fun x => f x - g x) = cubeIntegral f - cubeIntegral g := integral_sub (integrable_cube hf) (integrable_cube hg)

theorem cubeIntegral_neg (f : Space → ℝ) :
    cubeIntegral (-f ·) = -cubeIntegral f := integral_neg _

theorem cubeIntegral_const_mul c (f : Space → ℝ) :
    cubeIntegral (c * f ·) = c * cubeIntegral f := integral_const_mul _ _

theorem cubeIntegral_sum {ι} s (f : ι → Space → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    cubeIntegral (∑ i ∈ s, f i ·) = ∑ i ∈ s, cubeIntegral (f i) := integral_finsetSum s (fun i hi => integrable_cube (hf i hi))

theorem cubeIntegral_nonneg {f : Space → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeIntegral f := integral_nonneg fun y => hf (toSpace y)

theorem cubeIntegral_mono_on_cube {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y ∈ cube, f (toSpace y) ≤ g (toSpace y)) : cubeIntegral f ≤ cubeIntegral g := by
  apply integral_mono_ae (integrable_cube hf) (integrable_cube hg)
  filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
  exact hfg y hy

/-- A genuine coordinate derivative integrates to zero for a `C¹` unit-periodic field. -/
theorem cubeIntegral_partial_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hp : UnitPeriods f) i : cubeIntegral (spatialPartial i f) = 0 := by
  let g : Coords → ℝ := fun y => f (toSpace y)
  have hg : ContDiff ℝ 1 g := hf.comp toSpace.contDiff
  let F : Fin 3 → Coords → ℝ := fun k y => if k = i then g y else 0
  let F' : Fin 3 → Coords → Coords →L[ℝ] ℝ :=
    fun k y => if k = i then fderiv ℝ g y else 0
  have hA (y : Coords) :
      (∑ k, F' k y (Pi.single k 1)) = fderiv ℝ g y (Pi.single i 1) := by
    rw [Finset.sum_eq_single i]
    · simp [F']
    · intro k _ hki
      simp [F', hki]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  change (∫ y in Icc (0 : Coords) 1, spatialPartial i f (toSpace y)) = 0
  simpa [g, (fun {f : Space → ℝ} hf
      i y ↦ show fderiv ℝ (fun z => f (toSpace z)) y (Pi.single i 1) =
        spatialPartial i f (toSpace y) by
      change fderiv ℝ (f ∘ toSpace) y (Pi.single i 1) = _
      rw [(((hf.differentiable (by norm_num) (toSpace y)).hasFDerivAt.comp y
          toSpace.hasFDerivAt).fderiv)]
      rfl) hf i] using (show (∫ y in Icc (0 : Coords) 1,
      fderiv ℝ g y (Pi.single i 1)) = 0 by
          simpa [hA, (show ∀ k, ∀ y,
            F k (k.insertNth 1 y) = F k (k.insertNth 0 y) by
              intro k y
              by_cases hk : k = i
              · subst k
                simp [F, ite_eq_left rfl, g]
                rw [(fun i y ↦ show i.insertNth (1 : ℝ) y = (i.insertNth (0 : ℝ) y : Coords) + Pi.single i (1 : ℝ) by
                    ext k
                    by_cases hk : k = i
                    · subst k
                      simp
                    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
                      simp), map_add, toSpace_single]
                exact hp _ i
              · simp [F, hk])] using (integral_divergence_of_hasFDerivAt_off_countable'
                  (n := 2) (E := ℝ) (0 : Coords) 1 (by intro k; exact zero_le_one)
                  F F' ∅ countable_empty (show ∀ k, ContinuousOn (F k) (Icc (0 : Coords) 1) by
                      intro k
                      by_cases hk : k = i
                      · simpa [F, hk] using hg.continuous.continuousOn
                      · simpa [F, hk] using (continuous_const : Continuous (fun _ => (0 : ℝ))).continuousOn) (show ∀ y ∈ (univ.pi fun k => Ioo ((0 : Coords) k) ((1 : Coords) k)) \ ∅,
                    ∀ k, HasFDerivAt (F k) (F' k y) y by
                      intro y _ k
                      by_cases hk : k = i
                      · simpa [F, F', hk] using (hg.differentiable (by norm_num) y).hasFDerivAt
                      · simpa [F, F', hk] using (hasFDerivAt_const (0 : ℝ) y)) (show IntegrableOn (∑ k : Fin 3, F' k · (Pi.single k 1))
                    (Icc (0 : Coords) 1) by
                      simp_rw [hA]
                      exact ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const : Continuous (fun y => fderiv ℝ g y (Pi.single i 1))).integrableOn_Icc)))

theorem partial_mul {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) i x :
    spatialPartial i (fun y => f y * g y) x =
      f x * spatialPartial i g x + g x * spatialPartial i f x := by
  simp [spatialPartial, fderiv_fun_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x),
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- Integration by parts for actual coordinate partial derivatives on the unit torus. -/
theorem cubeIntegral_mul_partial {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hpf : UnitPeriods f) (hpg : UnitPeriods g) i :
    cubeIntegral (fun x => f x * spatialPartial i g x) =
      -cubeIntegral (fun x => g x * spatialPartial i f x) := by
  have hz := cubeIntegral_partial_eq_zero (hf.mul hg) (show UnitPeriods (fun x => f x * g x) by
      intro x k
      change f (x + coordinateVector k) * g (x + coordinateVector k) = f x * g x
      rw [hpf x k, hpg x k]) i
  rw [(funext (partial_mul hf hg i) : spatialPartial i (fun y => f y * g y) =
      fun x => f x * spatialPartial i g x + g x * spatialPartial i f x)] at hz
  rw [cubeIntegral_add (hf.continuous.fun_mul (continuous_partial hg i))
    (hg.continuous.fun_mul (continuous_partial hf i))] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem eq_zero_on_cube_of_integral_norm_sq_eq_zero
    {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Space → E}
    (hu : Continuous u) (hz : cubeIntegral (‖u ·‖ ^ 2) = 0) :
    ∀ y ∈ cube, u (toSpace y) = 0 := by
  intro y hy
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (((fun {f : Space → ℝ}
        hf (hn : ∀ x, 0 ≤ f x) (hz : cubeIntegral f = 0) ↦ show ∀ y ∈ cube, f (toSpace y) = 0 by
        exact Measure.eqOn_of_ae_eq ((integral_eq_zero_iff_of_nonneg (fun y => hn (toSpace y)) (integrable_cube hf)).1 hz : (fun y => f (toSpace y)) =ᵐ[cubeMeasure] 0) (hf.comp toSpace.continuous).continuousOn
          continuousOn_const (show cube ⊆ closure (interior cube) by
              exact (show closure (interior cube) = cube by
                  simp [cube, ← pi_univ_Icc, interior_pi_set (toFinite univ), interior_Icc,
                    closure_pi_set, Pi.zero_apply, Pi.one_apply, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]).symm.subset)) (hu.norm.pow 2)
      (fun _ => sq_nonneg _) hz) y hy))

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {F : ℝ × Space → E}

omit [NormedSpace ℝ E] in
theorem continuous_space_slice
    (hF : ContinuousOn F (I ×ˢ (univ : Set Space))) {t} (ht : t ∈ I) :
    Continuous (fun x => F (t, x)) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨ht, mem_univ _⟩)

omit [NormedSpace ℝ E] in
theorem continuousOn_time_slice
    (hF : ContinuousOn F (I ×ˢ (univ : Set Space))) x :
    ContinuousOn (fun t => F (t, x)) I :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, mem_univ _⟩)

omit [NormedSpace ℝ E] in
theorem continuousOn_time_cube
    (hF : ContinuousOn F (I ×ˢ (univ : Set Space))) :
    ContinuousOn (fun z => F (z.1, toSpace z.2)) (I ×ˢ cube) :=
  hF.comp (continuous_fst.prodMk (toSpace.continuous.comp continuous_snd)).continuousOn
    (fun _ hz => ⟨hz.1, mem_univ _⟩)

/-- Joint continuity on a compact time interval gives continuity of the actual
cube integral, including at the endpoints. -/
theorem cubeIntegral_continuousOn (hI : IsCompact I)
    (hF : ContinuousOn F (I ×ˢ (univ : Set Space))) :
    ContinuousOn (fun t => cubeIntegral (fun x => F (t, x))) I := by
  obtain ⟨C, hC⟩ := (hI.prod (show IsCompact cube from isCompact_Icc)).exists_bound_of_continuousOn
    (continuousOn_time_cube hF)
  unfold cubeIntegral
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro t ht
    apply ((continuous_space_slice hF ht).comp toSpace.continuous).aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
    exact hC (t, y) ⟨ht, hy⟩
  · exact integrable_const C
  · simp_all [Eventually.of_forall, continuousOn_time_slice]

theorem cubeIntegral_continuousOn_Icc {a b}
    (hF : ContinuousOn F (Icc a b ×ˢ (univ : Set Space))) :
    ContinuousOn (fun t => cubeIntegral (fun x => F (t, x))) (Icc a b) :=
  cubeIntegral_continuousOn isCompact_Icc hF

/-- Differentiation under the cube integral for a jointly `C¹` field on an open
time domain. The integrated quantity is its actual time-slice derivative. -/
theorem hasDerivAt_cubeIntegral_of_contDiffOn (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 F (I ×ˢ (univ : Set Space))) {t} (ht : t ∈ I) :
    HasDerivAt (fun s => cubeIntegral (fun x => F (s, x)))
      (cubeIntegral (fun x => deriv (fun s => F (s, x)) t)) t := by
  let G : ℝ × Space → E := fun z => fderiv ℝ F z (1, 0)
  have hA : IsOpen (I ×ˢ (univ : Set Space)) := hI.prod isOpen_univ
  have hG : ContinuousOn G (I ×ˢ (univ : Set Space)) :=
    (hF.continuousOn_fderiv_of_isOpen hA le_rfl).clm_apply continuousOn_const
  have hd : ∀ s ∈ I, ∀ x,
      HasDerivAt (fun r => F (r, x)) (G (s, x)) s := by
    intro s hs x
    exact ((hF.contDiffAt (hA.mem_nhds (⟨hs, mem_univ x⟩ : (s, x) ∈ I ×ˢ (univ : Set Space)))).differentiableAt (by norm_num) : DifferentiableAt ℝ F (s, x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  rw [(funext fun x => (hd t ht x).deriv : (fun x => deriv (fun s => F (s, x)) t) = fun x => G (t, x))]
  exact (fun {G : ℝ × Space → E} hI
      hF
      (hG : ContinuousOn G (I ×ˢ (univ : Set Space)))
      (hd : ∀ t ∈ I, ∀ x : Space, HasDerivAt (fun s => F (s, x)) (G (t, x)) t)
      {t : ℝ} (ht : t ∈ I) ↦ show HasDerivAt (fun s => cubeIntegral (fun x => F (s, x)))
        (cubeIntegral (fun x => G (t, x))) t by
      obtain ⟨ε, hε, hεI⟩ := nhds_basis_closedBall.mem_iff.1 (hI.mem_nhds ht)
      obtain ⟨C, hC⟩ := ((isCompact_closedBall t ε).prod (show IsCompact cube from isCompact_Icc) : IsCompact (closedBall t ε ×ˢ cube)).exists_bound_of_continuousOn ((continuousOn_time_cube hG).mono (Set.prod_mono hεI Subset.rfl) : ContinuousOn (fun z => G (z.1, toSpace z.2))
          (closedBall t ε ×ˢ cube))
      unfold cubeIntegral
      apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (x₀ := t) (μ := cubeMeasure)
        (F := fun s y => F (s, toSpace y)) (F' := fun s y => G (s, toSpace y))
        (bound := fun _ => C) (ball_mem_nhds _ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [hI.mem_nhds ht] with s hs
        exact ((continuous_space_slice hF hs).comp toSpace.continuous).aestronglyMeasurable
      · exact integrable_cube (f := fun x => F (t, x)) (continuous_space_slice hF ht)
      · exact ((continuous_space_slice hG ht).comp toSpace.continuous).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (show MeasurableSet cube from measurableSet_Icc)] with y hy
        intro s hs
        exact hC (s, y) ⟨ball_subset_closedBall hs, hy⟩
      · exact integrable_const C
      · exact Eventually.of_forall fun y s hs => hd s (hεI (ball_subset_closedBall hs)) (toSpace y)) hI hF.continuousOn hG hd ht

end TimeDependent

end NavierStokes.PeriodicIntegration
