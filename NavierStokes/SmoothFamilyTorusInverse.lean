module

public import NavierStokes.ParametricTorusInverse
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Conv
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.SimpLemmas
public import Init.TacticsExtra
public import Mathlib.Tactic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
open ContinuousLinearMap

@[expose] public section

/-!
# Actual torus inversion for smooth finite-dimensional parameter families

The source is an actual jointly smooth function. Fourier coefficients are
the unit-square integrals of that source. No output regularity or decay
assumptions are part of the construction.
-/

noncomputable section

namespace NavierStokes.SmoothFamilyTorusInverse

open Set Filter MeasureTheory TorusInverse
open scoped Topology ContDiff BigOperators

abbrev Point (P : Type) := P × Plane
abbrev Source (P : Type) := Point P → ℂ

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def slice (f : Source P) (p : P) : Plane → ℂ := fun Y => f (p, Y)

def Periodic (f : Source P) : Prop :=
  ∀ p, SmoothFourierData.UnitPeriodic (slice f p)

noncomputable def coefficient (f : Source P) (p : P) (k : Frequency) : ℂ :=
  SmoothFourierData.coefficient (slice f p) k

noncomputable def mean (f : Source P) (p : P) : ℂ := coefficient f p 0
def ZeroMean (f : Source P) : Prop := ∀ p, mean f p = 0

noncomputable def inverse (d : Direction) (f : Source P) (z : Point P) : ℂ :=
  directionalInverse d (coefficient f z.1) z.2

noncomputable def fixedPartial (v : Point P) (f : Source P) (z : Point P) : ℂ :=
  fderiv ℝ f z v

noncomputable def parameterPartial (v : P) (f : Source P) : Source P :=
  fixedPartial (v, 0) f

noncomputable def torusXJet (n : ℕ) (f : Source P) : Source P :=
  (fixedPartial (0, (1, 0)))^[n] f

noncomputable def swapTorus (f : Source P) : Source P :=
  fun z => f (z.1, (z.2.2, z.2.1))

theorem slice_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) p :
    ContDiff ℝ ∞ (slice f p) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

theorem fixedPartial_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) v :
    ContDiff ℝ ∞ (fixedPartial v f) :=
  (apply ℝ ℂ v).contDiff.comp (hf.fderiv_right (by simp))

theorem parameterPartial_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) v :
    ContDiff ℝ ∞ (parameterPartial v f) := fixedPartial_smooth hf (v, 0)

theorem fixedPartial_periodic {f} (hp : Periodic f) (v : Point P) :
    Periodic (fixedPartial v f) := by
  intro p Y k
  have hd := congrArg (fun g => fderiv ℝ g (p, Y)) (show (fun z => f (z + (0, ((k.1 : ℝ), (k.2 : ℝ))))) = f by
      funext z
      change f (z.1 + 0, z.2 + ((k.1 : ℝ), (k.2 : ℝ))) = f (z.1, z.2)
      simpa [slice] using hp z.1 z.2 k)
  rw [fderiv_comp_add_right] at hd
  simpa [slice, fixedPartial, Prod.mk_add_mk, add_zero] using
    congrArg (fun L => L v) hd

theorem parameterPartial_periodic {f} (hp : Periodic f) (v : P) :
    Periodic (parameterPartial v f) := fixedPartial_periodic hp (v, 0)

theorem torusXJet_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) n :
    ContDiff ℝ ∞ (torusXJet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      rw [torusXJet, Function.iterate_succ_apply']
      exact fixedPartial_smooth ih _

theorem swapTorus_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (swapTorus f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))

theorem slice_hasFDerivAt {f : Source P} (hf : ContDiff ℝ ∞ f) p Y :
    HasFDerivAt (slice f p)
      ((fderiv ℝ f (p, Y)).comp (inr ℝ P Plane)) Y :=
  ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp Y
    ((hasFDerivAt_const p Y).prodMk (hasFDerivAt_id Y))

theorem slice_torusXJet {f : Source P} (hf : ContDiff ℝ ∞ f) n p :
    slice (torusXJet n f) p = SmoothFourierData.xJet n (slice f p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [torusXJet, Function.iterate_succ_apply', SmoothFourierData.xJet_succ, ← ih]
      funext Y
      exact (congrArg (fun L => L (1, 0))
        (slice_hasFDerivAt (torusXJet_smooth hf n) p Y).fderiv).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem mean_eq_integral f (p : P) :
    mean f p = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (p, (x, y)) :=
  SmoothFourierData.coefficient_zero_eq_integral _

noncomputable def weightedSource (k : Frequency) (f : Source P) (q : (P × ℝ) × ℝ) : ℂ :=
  SmoothFourierData.kernel k (q.2, q.1.2) * f (q.1.1, (q.2, q.1.2))

theorem weightedSource_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) k :
    ContDiff ℝ ∞ (weightedSource k f) :=
  ((ParametricTorusInverse.kernel_smooth k).comp
    (contDiff_snd.prodMk contDiff_fst.snd)).mul
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))

theorem coefficient_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) k :
    ContDiff ℝ ∞ (coefficient f · k) := by
  simpa [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral,
    weightedSource, slice] using (TransportPrimitive.parameterIntegral_contDiff (TransportPrimitive.parameterIntegral_contDiff (weightedSource_smooth hf k) 0 1) 0 1)

/-- Restricting the actual family to a line only changes its external
parameter. It leaves every torus Fourier integral unchanged. -/
noncomputable def lineSource (f : Source P) (p v : P) : ParametricTorusInverse.Source :=
  fun z => f (p + z.1 • v, z.2)

theorem lineSource_smooth {f : Source P} (hf : ContDiff ℝ ∞ f) p v :
    ContDiff ℝ ∞ (lineSource f p v) :=
  hf.comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd)

theorem parameterPartial_lineSource {f : Source P} (hf : ContDiff ℝ ∞ f) p v :
    ParametricTorusInverse.parameterPartial (lineSource f p v) =
      lineSource (parameterPartial v f) p v := by
  funext z
  exact (ParametricTorusInverse.parameter_slice_hasDerivAt
    (lineSource_smooth hf p v) z.1 z.2).unique (show HasDerivAt (fun t => f (p + t • v, z.2))
      (parameterPartial v f (p + z.1 • v, z.2)) z.1 by
        apply ((hf.differentiable (by simp)) (p + z.1 • v, z.2)).hasFDerivAt.comp_hasDerivAt z.1
        simpa [one_smul, id_eq] using
          (((hasDerivAt_id z.1).smul_const v |>.const_add p).prodMk
            (hasDerivAt_const z.1 z.2)))

theorem coefficient_fderiv_apply {f : Source P} (hf : ContDiff ℝ ∞ f)
    k p v :
    fderiv ℝ (coefficient f · k) p v =
      coefficient (parameterPartial v f) p k := by
  have hs := ParametricTorusInverse.coefficient_hasDerivAt (lineSource_smooth hf p v) k 0
  rw [parameterPartial_lineSource hf p v] at hs
  change HasDerivAt (fun t => coefficient f (p + t • v) k)
    (coefficient (parameterPartial v f) (p + (0 : ℝ) • v) k) 0 at hs
  simpa [zero_smul, add_zero] using (show HasDerivAt (fun t : ℝ => coefficient f (p + t • v) k)
      (fderiv ℝ (coefficient f · k) p v) 0 by
      apply (((coefficient_smooth hf k).differentiable (by simp) p).hasFDerivAt : HasFDerivAt (coefficient f · k)
      (fderiv ℝ (coefficient f · k) p) p).comp_hasDerivAt_of_eq (0 : ℝ)
      · simpa [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
      · simp).unique hs

theorem parameterPartial_zeroMean {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hm : ZeroMean f) v : ZeroMean (parameterPartial v f) := by
  intro p
  have hd := coefficient_fderiv_apply hf 0 p v
  rw [(funext hm : (coefficient f · 0) = fun _ => (0 : ℂ))] at hd
  simp [fderiv_fun_const] at hd
  exact hd.symm

theorem exists_uniform_coefficient_bound {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) n {K} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ k,
      weight k ^ n * ‖coefficient f p k‖ ≤ C := by
  let T : Set (Point P) := K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hT : IsCompact T := hK.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C₀, h₀⟩ := hT.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C₁, h₁⟩ := hT.exists_bound_of_continuousOn
    (torusXJet_smooth hf n).continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := hT.exists_bound_of_continuousOn
    (torusXJet_smooth (swapTorus_smooth hf) n).continuous.continuousOn
  let C := max 0 (max C₀ (max C₁ C₂))
  refine ⟨3 ^ n * C, mul_nonneg (by positivity) (le_max_left _ _ : 0 ≤ C), ?_⟩
  intro p hA k
  apply SmoothFourierData.coefficient_polynomial_bound (slice_smooth hf p) (hp p) n <;> intro x hx y hy
  · exact (h₀ (p, (x, y)) ⟨hA, hx, hy⟩).trans ((le_max_left _ _).trans (le_max_right _ _) : C₀ ≤ C)
  · rw [← slice_torusXJet hf n p]
    exact (h₁ (p, (x, y)) ⟨hA, hx, hy⟩).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) : C₁ ≤ C)
  · change ‖SmoothFourierData.xJet n (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) n p]
    exact (h₂ (p, (x, y)) ⟨hA, hx, hy⟩).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) : C₂ ≤ C)

open ParametricTorusInverse (PolynomialGrowth multiplierX multiplierY)

noncomputable def applyMultiplier (m : Frequency → ℂ) (f : Source P) (z : Point P) : ℂ :=
  series (fun k => m k * coefficient f z.1 k) z.2

theorem multiplied_coeff_rapid {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) p :
    Rapid (fun k => m k * coefficient f p k) :=
  hm.rapid_mul (SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p))

theorem uniform_multiplied_coeff_bound {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {K} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ k,
      ‖m k * coefficient f p k‖ ≤ C * (weight k ^ 4)⁻¹ := by
  obtain ⟨s, M, hM, hm⟩ := hm
  obtain ⟨B, hB, hb⟩ := exists_uniform_coefficient_bound hf hp (s + 4) hK
  exact ⟨M * B, mul_nonneg hM hB,
    fun p hp k => ParametricTorusInverse.multiplied_coeff_bound hM hm (hb p hp) k⟩

section JetNorms

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_jet_partial {f : E → F} (hf : ContDiff ℝ ∞ f) v n z :
    ‖iteratedFDeriv ℝ n (fderiv ℝ f · v) z‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖ := by
  simpa [norm_iteratedFDeriv_fderiv] using
    (norm_iteratedFDeriv_clm_apply_const
      (hf.fderiv_right (by simp)).contDiffAt (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)
      (c := v) (x := z))

theorem norm_jet_linear (L : F →L[ℝ] G) {f}
    (hf : ContDiff ℝ ∞ f) n (z : E) :
    ‖iteratedFDeriv ℝ n (fun x => L (f x)) z‖ ≤
      ‖L‖ * ‖iteratedFDeriv ℝ n f z‖ := by
  rw [show (fun x => L (f x)) = L ∘ f from rfl,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top : (n : WithTop ℕ∞) ≤ ∞)]
  exact L.norm_compContinuousMultilinearMap_le _

theorem norm_jet_add {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    n z :
    ‖iteratedFDeriv ℝ n (fun x => f x + g x) z‖ ≤
      ‖iteratedFDeriv ℝ n f z‖ + ‖iteratedFDeriv ℝ n g z‖ := by
  change ‖iteratedFDeriv ℝ n (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top)).contDiffAt
    (hg.of_le (by exact_mod_cast le_top)).contDiffAt]
  exact norm_add_le _ _

theorem norm_jet_sum {ι : Type} [Fintype ι] {f : ι → E → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) n z :
    ‖iteratedFDeriv ℝ n (∑ i, f i ·) z‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ n (f i) z‖ := by
  rw [(iteratedFDeriv_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      (hf i).of_le (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)))]
  simpa [Finset.sum_apply] using norm_sum_le Finset.univ (fun i => iteratedFDeriv ℝ n (f i) z)

noncomputable def repeatPartial (v : E) (n : ℕ) (f : E → F) : E → F :=
  (fun g x => fderiv ℝ g x v)^[n] f

theorem norm_repeatPartial {f : E → F} (hf : ContDiff ℝ ∞ f)
    v n z :
    ‖repeatPartial v n f z‖ ≤ ‖v‖ ^ n * ‖iteratedFDeriv ℝ n f z‖ := by
  induction n generalizing f with
  | zero => simp [repeatPartial]
  | succ n ih =>
      rw [repeatPartial, Function.iterate_succ_apply]
      calc
        _ ≤ ‖v‖ ^ n * ‖iteratedFDeriv ℝ n (fderiv ℝ f · v) z‖ := ih ((apply ℝ F v).contDiff.comp (hf.fderiv_right (by simp)) : ContDiff ℝ ∞ (fderiv ℝ f · v))
        _ ≤ ‖v‖ ^ n * (‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f z‖) :=
          mul_le_mul_of_nonneg_left (norm_jet_partial hf v n z) (by positivity)
        _ = _ := by rw [pow_succ]; ring


end JetNorms

section TorusWords
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

end TorusWords

section FiniteDimensional

variable [FiniteDimensional ℝ P]

abbrev BasisIndex (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  Fin (Module.finrank ℝ P)

noncomputable def parameterBasis : Module.Basis (BasisIndex P) ℝ P := Module.finBasis ℝ P
noncomputable def parameterCoord (i : BasisIndex P) : P →L[ℝ] ℝ :=
  ((parameterBasis (P := P)).coord i).toContinuousLinearMap

noncomputable def parameterLift (i : BasisIndex P) : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  smulRightL ℝ (Point P) ℂ
    ((parameterCoord i).comp (fst ℝ P Plane))

noncomputable def torusLiftX : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  smulRightL ℝ (Point P) ℂ
    (dx.comp (snd ℝ P Plane))

noncomputable def torusLiftY : ℂ →L[ℝ] (Point P →L[ℝ] ℂ) :=
  smulRightL ℝ (Point P) ℂ
    (dy.comp (snd ℝ P Plane))

@[simp] theorem parameterLift_apply i c (v : Point P) :
    parameterLift i c v = parameterCoord i v.1 • c := rfl

omit [FiniteDimensional ℝ P] in
@[simp] theorem torusLiftX_apply c (v : Point P) :
    torusLiftX c v = v.2.1 • c := rfl

omit [FiniteDimensional ℝ P] in
@[simp] theorem torusLiftY_apply c (v : Point P) :
    torusLiftY c v = v.2.2 • c := rfl

noncomputable def multiplierTermDerivative (m : Frequency → ℂ) (f : Source P)
    (k : Frequency) (z : Point P) : Point P →L[ℝ] ℂ :=
  (∑ i, parameterLift i
    (m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k * mode k z.2)) +
  torusLiftX (multiplierX m k * coefficient f z.1 k * mode k z.2) +
  torusLiftY (multiplierY m k * coefficient f z.1 k * mode k z.2)

theorem hasFDerivAt_applyMultiplier {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) z :
    HasFDerivAt (applyMultiplier m f) (∑' k, multiplierTermDerivative m f k z) z := by
  obtain ⟨C, hC, hb⟩ := (fun {m : Frequency → ℂ} hm
      {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
      {K : Set P} (hK : IsCompact K) ↦ show ∃ C, 0 ≤ C ∧ ∀ z, z.1 ∈ K → ∀ k,
        ‖multiplierTermDerivative m f k z‖ ≤ C * (weight k ^ 4)⁻¹ by
      choose CP hCP hP using (fun i => uniform_multiplied_coeff_bound hm
          (parameterPartial_smooth hf (parameterBasis i))
          (parameterPartial_periodic hp (parameterBasis i)) hK)
      obtain ⟨CX, hCX, hX⟩ := uniform_multiplied_coeff_bound hm.mulX hf hp hK
      obtain ⟨CY, hCY, hY⟩ := uniform_multiplied_coeff_bound hm.mulY hf hp hK
      have hA : 0 ≤ ∑ i : BasisIndex P, ‖parameterLift i‖ * CP i :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg (parameterLift i)) (hCP i))
      refine ⟨(∑ i : BasisIndex P, ‖parameterLift i‖ * CP i) +
        ‖torusLiftX (P := P)‖ * CX + ‖torusLiftY (P := P)‖ * CY, by positivity, ?_⟩
      intro z hz k
      apply ((fun m f
          k (z : Point P) ↦ show ‖multiplierTermDerivative m f k z‖ ≤
            (∑ i : BasisIndex P, ‖parameterLift i‖ *
              ‖m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k‖) +
            ‖torusLiftX (P := P)‖ * ‖multiplierX m k * coefficient f z.1 k‖ +
            ‖torusLiftY (P := P)‖ * ‖multiplierY m k * coefficient f z.1 k‖ by
          unfold multiplierTermDerivative
          apply (norm_add_le _ _).trans
          apply add_le_add
          · apply (norm_add_le _ _).trans
            apply add_le_add
            · apply (norm_sum_le _ _).trans
              apply Finset.sum_le_sum
              intro i hi
              simpa only [norm_mul, norm_mode, mul_one] using
                (parameterLift i).le_opNorm
                  (m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k * mode k z.2)
            · simpa only [norm_mul, norm_mode, mul_one] using
                    (torusLiftX (P := P)).le_opNorm (multiplierX m k * coefficient f z.1 k * mode k z.2)
          · simpa only [norm_mul, norm_mode, mul_one] using
                  (torusLiftY (P := P)).le_opNorm (multiplierY m k * coefficient f z.1 k * mode k z.2)) m f k z).trans
      calc
        _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ * (CP i * (weight k ^ 4)⁻¹)) +
            ‖torusLiftX (P := P)‖ * (CX * (weight k ^ 4)⁻¹) +
            ‖torusLiftY (P := P)‖ * (CY * (weight k ^ 4)⁻¹) := by
          gcongr with i
          · exact hP i z.1 hz k
          · exact hX z.1 hz k
          · exact hY z.1 hz k
        _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul]; ring) hm hf hp
    (isCompact_closedBall z.1 (1 : ℝ))
  exact hasFDerivAt_tsum_of_isPreconnected (SmoothFourierData.summable_weight_inv_four.mul_left C) Metric.isOpen_ball
    (convex_ball z (1 : ℝ)).isPreconnected
    (fun k w _ => (fun {f : Source P} hf
      m k z ↦ show HasFDerivAt (fun w => m k * coefficient f w.1 k * mode k w.2)
        (multiplierTermDerivative m f k z) z by
        let L := fderiv ℝ (coefficient f · k) z.1
        rw [(show multiplierTermDerivative m f k z =
            (m k * coefficient f z.1 k) •
              (mode k z.2 • ((phase k).comp (snd ℝ P Plane))) +
            mode k z.2 • (m k • (L.comp (fst ℝ P Plane))) by
            apply ContinuousLinearMap.ext
            intro v
            simp only [multiplierTermDerivative, _root_.add_apply,
              _root_.sum_apply, parameterLift_apply, torusLiftX_apply, torusLiftY_apply]
            rw [(show (∑ i, parameterCoord i v.1 •
                (m k * coefficient (parameterPartial (parameterBasis i) f) z.1 k * mode k z.2)) =
                mode k z.2 * (m k * L v.1) by
                rw [(fun L v ↦ show L v = ∑ i, parameterCoord i v • L (parameterBasis i) by
                    conv_lhs => rw [← (parameterBasis (P := P)).sum_repr v]
                    simp only [map_sum, map_smul, parameterCoord, Module.Basis.coord_apply,
                      LinearMap.coe_toContinuousLinearMap']) L v.1]
                simp_rw [show ∀ i, L (parameterBasis i) =
                  coefficient (parameterPartial (parameterBasis i) f) z.1 k from
                    fun i => coefficient_fderiv_apply hf k z.1 _, Complex.real_smul]
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring)]
            change mode k z.2 * (m k * L v.1) +
                v.2.1 • (freqX k * m k * coefficient f z.1 k * mode k z.2) +
                v.2.2 • (freqY k * m k * coefficient f z.1 k * mode k z.2) =
              (m k * coefficient f z.1 k) •
                (mode k z.2 • (v.2.1 • freqX k + v.2.2 • freqY k)) +
              mode k z.2 • (m k • L v.1)
            simp only [Complex.real_smul, smul_eq_mul]
            ring)]
        exact (((((coefficient_smooth hf k).differentiable (by simp) z.1).hasFDerivAt.comp z
            (hasFDerivAt_fst)) : HasFDerivAt (fun w => coefficient f w.1 k)
            (L.comp (fst ℝ P Plane)) z).const_mul (m k)).mul (((phase k).hasFDerivAt.comp z (hasFDerivAt_snd)).cexp : HasFDerivAt (fun w => mode k w.2)
            (mode k z.2 • ((phase k).comp (snd ℝ P Plane))) z)) hf m k w)
    (fun k w hw => hb w ((show ∀ w ∈ Metric.ball z 1, w.1 ∈ Metric.closedBall z.1 1 by
        intro w hw
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_fst_le (w - z)).trans (le_of_lt (by
          simpa only [dist_eq_norm] using Metric.mem_ball.1 hw))) w hw) k)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (summable_terms (multiplied_coeff_rapid hm hf hp z.1) z.2)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))

theorem fderiv_applyMultiplier {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) z :
    fderiv ℝ (applyMultiplier m f) z =
      (∑ i, parameterLift i
        (applyMultiplier m (parameterPartial (parameterBasis i) f) z)) +
      torusLiftX (applyMultiplier (multiplierX m) f z) +
      torusLiftY (applyMultiplier (multiplierY m) f z) := by
  have hP := fun i => summable_terms (multiplied_coeff_rapid hm
    (parameterPartial_smooth hf (parameterBasis i))
    (parameterPartial_periodic hp (parameterBasis i)) z.1) z.2
  have hLP := fun i => (parameterLift i).summable (hP i)
  have hX := summable_terms (multiplied_coeff_rapid hm.mulX hf hp z.1) z.2
  have hY := summable_terms (multiplied_coeff_rapid hm.mulY hf hp z.1) z.2
  rw [(hasFDerivAt_applyMultiplier hm hf hp z).fderiv]
  simp [multiplierTermDerivative]
  simp only [Summable.tsum_add ((summable_sum fun i hi => hLP i).add ((torusLiftX (P := P)).summable hX)) ((torusLiftY (P := P)).summable hY), Summable.tsum_add (summable_sum fun i hi => hLP i) ((torusLiftX (P := P)).summable hX), Summable.tsum_finsetSum (fun i hi => hLP i)]
  congr 2
  · apply Finset.sum_congr rfl
    intro i hi
    exact ((parameterLift i).map_tsum (hP i)).symm
  · exact ((torusLiftX (P := P)).map_tsum hX).symm
  · exact ((torusLiftY (P := P)).map_tsum hY).symm

theorem applyMultiplier_smooth_nat (n : ℕ) {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ContDiff ℝ n (applyMultiplier m f) := by
  induction n generalizing m f with
  | zero =>
      exact contDiff_zero.2 (show Differentiable ℝ (applyMultiplier m f) from
        fun z => (hasFDerivAt_applyMultiplier hm hf hp z).differentiableAt).continuous
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
        contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hasFDerivAt_applyMultiplier hm hf hp z).differentiableAt, by simp, ?_⟩
      simp only [(funext (fderiv_applyMultiplier hm hf hp) : fderiv ℝ (applyMultiplier m f) = fun z => (∑ i, parameterLift i (applyMultiplier m (parameterPartial (parameterBasis i) f) z)) + torusLiftX (applyMultiplier (multiplierX m) f z) + torusLiftY (applyMultiplier (multiplierY m) f z))]
      exact ((ContDiff.sum (fun i (_ : i ∈ (Finset.univ : Finset (BasisIndex P))) => (show ∀ i, ContDiff ℝ n (fun z =>
          parameterLift i (applyMultiplier m (parameterPartial (parameterBasis i) f) z)) by
            intro i
            exact (parameterLift i).contDiff.comp
              (ih hm (parameterPartial_smooth hf (parameterBasis i))
                (parameterPartial_periodic hp (parameterBasis i)))) i) : ContDiff ℝ n (fun z =>
          ∑ i, parameterLift i
            (applyMultiplier m (parameterPartial (parameterBasis i) f) z))).add ((torusLiftX (P := P)).contDiff.comp (ih hm.mulX hf hp) : ContDiff ℝ n (fun z =>
          torusLiftX (P := P) (applyMultiplier (multiplierX m) f z)))).add ((torusLiftY (P := P)).contDiff.comp (ih hm.mulY hf hp) : ContDiff ℝ n (fun z =>
          torusLiftY (P := P) (applyMultiplier (multiplierY m) f z)))

theorem applyMultiplier_smooth {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    ContDiff ℝ ∞ (applyMultiplier m f) := by grind [contDiff_infty, applyMultiplier_smooth_nat]

theorem inverse_smooth d {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ContDiff ℝ ∞ (inverse d f) :=
  applyMultiplier_smooth (ParametricTorusInverse.inverseMultiplier_growth d) hf hp

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem inverse_periodic d (f : Source P) : Periodic (inverse d f) := by
  intro p Y k
  exact directionalInverse_periodic d (coefficient f p) Y k.1 k.2

omit [FiniteDimensional ℝ P] in
theorem mean_applyMultiplier {m} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) p :
    mean (applyMultiplier m f) p = m 0 * mean f p := by
  have ha := multiplied_coeff_rapid hm hf hp p
  let g : C(Torus, ℂ) :=
    ⟨torusSeries (fun k => m k * coefficient f p k), continuous_torusSeries ha⟩
  change SmoothFourierData.coefficient (slice (applyMultiplier m f) p) 0 = _
  rw [← (show SmoothFourierData.torusLift g = slice (applyMultiplier m f) p by
      funext Y
      exact (series_eq_torusSeries (fun k => m k * coefficient f p k) Y).symm), SmoothFourierData.coefficient_zero_eq_mean]
  exact integral_torusSeries ha

omit [FiniteDimensional ℝ P] in
theorem inverse_zeroMean d {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ZeroMean (inverse d f) := by
  intro p
  change mean (applyMultiplier (multiplier d) f) p = 0
  rw [mean_applyMultiplier (ParametricTorusInverse.inverseMultiplier_growth d) hf hp p]
  simp [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, zero_mul]

noncomputable def directionalPartial (d : Direction) (f : Source P) (z : Point P) : ℂ :=
  fderiv ℝ f z (0, vector d)

theorem inverse_solves d {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) (hm : ZeroMean f) : directionalPartial d (inverse d f) = f := by
  funext z
  exact (congrArg (fun L => L (vector d))
      (slice_hasFDerivAt (inverse_smooth d hf hp) z.1 z.2).fderiv).symm.trans (SmoothFourierData.inverse_solves_smooth_periodic d
      (slice_smooth hf z.1) (hp z.1) (by
        change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, f (z.1, (x, y))) = 0
        rw [← mean_eq_integral]
        exact hm z.1) z.2)

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem inverse_preserves_parameter_support d f (S : Set P)
    (hs : ∀ p, p ∉ S → ∀ Y, f (p, Y) = 0) :
    ∀ p, p ∉ S → ∀ Y, inverse d f (p, Y) = 0 := by
  apply TorusInverse.inverse_preserves_parameter_support d (coefficient f) S
  intro p hp k
  simp [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral, slice,
    hs p hp, mul_zero, intervalIntegral.integral_zero]

/-- A prefix of actual full joint Fréchet-jet bounds on a parameter set.
The torus argument ranges over the whole universal cover. -/
def JetBound (f : Source P) (S : Set P) (n : ℕ) (C : ℝ) : Prop :=
  ∀ j ≤ n, ∀ p ∈ S, ∀ Y, ‖iteratedFDeriv ℝ j f (p, Y)‖ ≤ C

omit [FiniteDimensional ℝ P] in
theorem JetBound.fixedPartial {f : Source P} (hf : ContDiff ℝ ∞ f)
    {S} {n} {C} (h : JetBound f S (n + 1) C) v :
    JetBound (fixedPartial v f) S n (‖v‖ * C) := by
  intro j hj p hp Y
  exact (norm_jet_partial hf v j (p, Y)).trans
    (mul_le_mul_of_nonneg_left (h (j + 1) (Nat.add_le_add_right hj 1) p hp Y)
      (norm_nonneg _))

omit [FiniteDimensional ℝ P] in
theorem norm_torusXJet_le {f : Source P} (hf : ContDiff ℝ ∞ f) n z :
    ‖torusXJet n f z‖ ≤ ‖iteratedFDeriv ℝ n f z‖ := by
  have h := norm_repeatPartial hf (0, (1, 0)) n z
  simp [(show ‖((0 : P), ((1 : ℝ), (0 : ℝ)))‖ = 1 by simp [Prod.norm_def]), one_pow, one_mul] at h
  exact h

omit [FiniteDimensional ℝ P] in
theorem coefficient_moment_bound {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S} l {C} (h : JetBound f S (l + 4) C)
    p (hps : p ∈ S) :
    coeffSeminorm l (coefficient f p) ≤
      (3 ^ (l + 4) * C) * ∑' k, (weight k ^ 4)⁻¹ := by
  apply SmoothFourierData.coefficient_seminorm_bound (slice_smooth hf p) (hp p) l <;> intro x hx y hy
  · simpa [slice, norm_iteratedFDeriv_zero] using h 0 (by omega) p hps (x, y)
  · rw [← slice_torusXJet hf (l + 4) p]
    exact (norm_torusXJet_le hf (l + 4) (p, (x, y))).trans
      (h (l + 4) le_rfl p hps (x, y))
  · change ‖SmoothFourierData.xJet (l + 4) (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) (l + 4) p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) (l + 4) (p, (x, y))).trans
    rw [(fun f n z ↦ show ‖iteratedFDeriv ℝ n (swapTorus f) z‖ =
        ‖iteratedFDeriv ℝ n f (z.1, (z.2.2, z.2.1))‖ by
        let e : Point P ≃ₗᵢ[ℝ] Point P :=
          { toLinearEquiv := (LinearEquiv.refl ℝ P).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)
            norm_map' := fun z => by
              change max ‖z.1‖ (max ‖z.2.2‖ ‖z.2.1‖) = max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
              rw [max_comm ‖z.2.2‖ ‖z.2.1‖] }
        exact e.norm_iteratedFDeriv_comp_right f z n)]
    exact h (l + 4) le_rfl p hps (y, x)

noncomputable def multiplierJetConstant : ℕ → ℕ → ℝ
  | 0, l => 3 ^ (l + 4) * ∑' k, (weight k ^ 4)⁻¹
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        multiplierJetConstant n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        multiplierJetConstant n (l + 1)

theorem multiplierJetConstant_nonneg n l : 0 ≤ multiplierJetConstant (P := P) n l := by
  induction n generalizing l with
  | zero => unfold multiplierJetConstant; positivity
  | succ n ih =>
      rw [multiplierJetConstant]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i hi => by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

theorem applyMultiplier_finiteJets n l :
    ∃ K, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k, ‖m k‖ ≤ B * weight k ^ l) →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 4) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), multiplierJetConstant (P := P) j l
  refine ⟨K, (Finset.sum_nonneg (fun j hj => multiplierJetConstant_nonneg j l) : 0 ≤ K), ?_⟩
  intro m B hB hm f S C hf hp hC h j hj p hps Y
  apply ((fun (n l : ℕ) {m : Frequency → ℂ}
      {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, ‖m k‖ ≤ B * weight k ^ l)
      {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
      {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 4) C)
      p (hps : p ∈ S) Y ↦ show ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
        multiplierJetConstant (P := P) n l * B * C by
      have hmg : PolynomialGrowth m := ⟨l, B, hB, hm⟩
      induction n generalizing l m B f C with
      | zero =>
          rw [norm_iteratedFDeriv_zero]
          calc
            _ ≤ coeffSeminorm 0 (fun k => m k * coefficient f p k) :=
              norm_series_le (multiplied_coeff_rapid hmg hf hp p) Y
            _ ≤ B * coeffSeminorm l (coefficient f p) := (show coeffSeminorm 0 (fun k => m k * coefficient f p k) ≤
              B * coeffSeminorm l (coefficient f p) by
                simpa [coeffSeminorm, pow_zero, one_mul, tsum_mul_left] using ((multiplied_coeff_rapid hmg hf hp p).summable_norm.tsum_le_tsum (show ∀ k, ‖m k * coefficient f p k‖ ≤
                      B * (weight k ^ l * ‖coefficient f p k‖) by
                      intro k
                      rw [norm_mul]
                      exact (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (by ring))
                    (((SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p)) l).mul_left B)))
            _ ≤ B * ((3 ^ (l + 4) * C) * ∑' k, (weight k ^ 4)⁻¹) :=
              mul_le_mul_of_nonneg_left
                (coefficient_moment_bound hf hp l (by simpa [zero_add] using h) p hps) hB
            _ = _ := by simp [multiplierJetConstant]; ring
      | succ n ih =>
          let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
          have hG : ∀ i, ContDiff ℝ ∞ (G i) :=
            fun i => parameterPartial_smooth hf _
          have hPG : ∀ i, Periodic (G i) :=
            fun i => parameterPartial_periodic hp _
          have hA : JetBound f S (n + (l + 1) + 4) C := by grind
          have hLS (i : BasisIndex P) : ContDiff ℝ ∞
              (fun z => parameterLift i (applyMultiplier m (G i) z)) :=
            (parameterLift i).contDiff.comp (applyMultiplier_smooth hmg (hG i) (hPG i))
          have hD := ContDiff.sum (fun i (_ : i ∈ (Finset.univ : Finset (BasisIndex P))) => hLS i)
          have hLX : ContDiff ℝ ∞
              (fun z => torusLiftX (P := P) (applyMultiplier (multiplierX m) f z)) :=
            (torusLiftX (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulX hf hp)
          simp only [← norm_iteratedFDeriv_fderiv, (funext (fderiv_applyMultiplier hmg hf hp) : fderiv ℝ (applyMultiplier m f) = fun z => (∑ i, parameterLift i (applyMultiplier m (G i) z)) + torusLiftX (P := P) (applyMultiplier (multiplierX m) f z) + torusLiftY (P := P) (applyMultiplier (multiplierY m) f z))]
          apply (norm_jet_add (hD.add hLX) ((torusLiftY (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulY hf hp) : ContDiff ℝ ∞
              (fun z => torusLiftY (P := P) (applyMultiplier (multiplierY m) f z))) n (p, Y)).trans
          apply (add_le_add_left (norm_jet_add hD hLX n (p, Y)) _).trans
          apply (add_le_add_left (add_le_add_left (norm_jet_sum hLS n (p, Y)) _) _).trans
          calc
            _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ *
                  (multiplierJetConstant (P := P) n l * B *
                    (‖(parameterBasis i, (0 : Plane))‖ * C))) +
                ‖torusLiftX (P := P)‖ *
                  (multiplierJetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) +
                ‖torusLiftY (P := P)‖ *
                  (multiplierJetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
              apply add_le_add
              · apply add_le_add
                · apply Finset.sum_le_sum
                  intro i hi
                  exact (norm_jet_linear (parameterLift i)
                    (applyMultiplier_smooth hmg (hG i) (hPG i)) n (p, Y)).trans
                    (mul_le_mul_of_nonneg_left ((show ∀ i,
                  ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
                  multiplierJetConstant (P := P) n l * B *
                  (‖(parameterBasis i, (0 : Plane))‖ * C) by
                        intro i
                        apply ih l hB hm (hG i) (hPG i) (mul_nonneg (norm_nonneg _) hC)
                        · have hi := h.fixedPartial hf (parameterBasis i, (0 : Plane))
                          convert! hi using 1
                          omega
                        · exact hmg) i) (norm_nonneg _))
                · exact (norm_jet_linear (torusLiftX (P := P))
                        (applyMultiplier_smooth hmg.mulX hf hp) n (p, Y)).trans
                        (mul_le_mul_of_nonneg_left (ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (show ∀ k, ‖multiplierX m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) by
                            intro k
                            rw [multiplierX, norm_mul]
                            calc
                              _ ≤ (‖omega‖ * weight k) * (B * weight k ^ l) :=
                                mul_le_mul (norm_freqX_le k) (hm k) (norm_nonneg _)
                                  (mul_nonneg (norm_nonneg _) (weight_pos k).le)
                              _ = _ := by rw [pow_succ]; ring) hf hp hC hA hmg.mulX) (norm_nonneg _))
              · exact (norm_jet_linear (torusLiftY (P := P))
                      (applyMultiplier_smooth hmg.mulY hf hp) n (p, Y)).trans
                      (mul_le_mul_of_nonneg_left (ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (show ∀ k, ‖multiplierY m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) by
                          intro k
                          rw [multiplierY, norm_mul]
                          calc
                            _ ≤ (‖omega‖ * weight k) * (B * weight k ^ l) :=
                              mul_le_mul (norm_freqY_le k) (hm k) (norm_nonneg _)
                                (mul_nonneg (norm_nonneg _) (weight_pos k).le)
                            _ = _ := by rw [pow_succ]; ring) hf hp hC hA hmg.mulY) (norm_nonneg _))
            _ = _ := by
              rw [multiplierJetConstant]
              rw [(show (∑ i : BasisIndex P, ‖parameterLift i‖ *
                  (multiplierJetConstant (P := P) n l * B *
                    (‖(parameterBasis i, (0 : Plane))‖ * C))) =
                  (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                    multiplierJetConstant (P := P) n l * B * C by
                  simp [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring)]
              ring) j l hB hm hf hp hC
    (((fun {f : Source P} {S : Set P} {n m : ℕ} {C : ℝ}
      (h : JetBound f S n C) hm ↦ ((fun j hj => h j (hj.trans hm)) : JetBound f S m C)) h) (by omega)) p hps Y).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k hk => multiplierJetConstant_nonneg k l)
      (Finset.mem_range.2 (by omega)) : multiplierJetConstant (P := P) j l ≤ K) hB) hC

/-- Uniform full-tensor bound with five torus derivatives lost. The
constant is chosen before the source, parameter set, or input bound. -/
theorem inverse_finiteJets d n :
    ∃ K, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 5) C → JetBound (inverse d f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets (P := P) n 1
  refine ⟨K * (6 * ‖omega⁻¹‖), by positivity, ?_⟩
  intro f S C hf hp hC h
  exact (hb (multiplier d) (6 * ‖omega⁻¹‖) (by positivity)
      (fun k => by simpa [pow_one] using norm_multiplier_le d k)
      f S C hf hp hC (by simpa [Nat.add_assoc] using h))

noncomputable def nonzeroMultiplier (k : Frequency) : ℂ := if k = 0 then 0 else 1

attribute [local simp] nonzeroMultiplier

theorem nonzeroMultiplier_growth : PolynomialGrowth nonzeroMultiplier := by
  refine ⟨0, 1, zero_le_one, ?_⟩
  intro k
  by_cases hk : k = 0 <;> simp [hk]

noncomputable def nonbarPart (f : Source P) (z : Point P) : ℂ := f z - mean f z.1

omit [FiniteDimensional ℝ P] in
theorem nonbarPart_eq_applyMultiplier {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : nonbarPart f = applyMultiplier nonzeroMultiplier f := by
  funext z
  change f z - mean f z.1 = ∑' k, nonzeroMultiplier k * coefficient f z.1 k * mode k z.2
  rw [(show (fun k => nonzeroMultiplier k * coefficient f z.1 k * mode k z.2) =
      (fun k => coefficient f z.1 k * mode k z.2) -
        (if · = 0 then coefficient f z.1 0 else 0) by
      funext k
      by_cases hk : k = 0
      · simp_all [mode, phase, freqX, freqY, liftX, liftY]
      · simp [hk])]
  change f z - mean f z.1 = ∑' k,
    (coefficient f z.1 k * mode k z.2 - if k = 0 then coefficient f z.1 0 else 0)
  have ht := Summable.tsum_sub (summable_terms (SmoothFourierData.rapid_coefficient (slice_smooth hf z.1) (hp z.1)) z.2) ((hasSum_ite_eq 0 _).summable : Summable (fun k : Frequency => if k = 0 then coefficient f z.1 0 else 0))
  change (∑' k, (coefficient f z.1 k * mode k z.2 -
      if k = 0 then coefficient f z.1 0 else 0)) =
    (∑' k, coefficient f z.1 k * mode k z.2) -
      (∑' k, if k = 0 then coefficient f z.1 0 else 0) at ht
  rw [ht, (hasSum_ite_eq (0 : Frequency) (coefficient f z.1 0)).tsum_eq]
  rw [show (∑' k, coefficient f z.1 k * mode k z.2) = f z from
    SmoothFourierData.series_coefficient (slice_smooth hf z.1) (hp z.1) z.2]
  rfl

theorem nonbarPart_smooth {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ContDiff ℝ ∞ (nonbarPart f) := by
  rw [nonbarPart_eq_applyMultiplier hf hp]
  exact applyMultiplier_smooth nonzeroMultiplier_growth hf hp

omit [FiniteDimensional ℝ P] in
theorem nonbarPart_zeroMean {f : Source P} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f) : ZeroMean (nonbarPart f) := by
  rw [nonbarPart_eq_applyMultiplier hf hp]
  intro p
  rw [mean_applyMultiplier nonzeroMultiplier_growth hf hp p]
  simp

theorem nonbarPart_finiteJets n :
    ∃ K, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 4) C → JetBound (nonbarPart f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets (P := P) n 0
  refine ⟨K, hK, ?_⟩
  intro f S C hf hp hC h
  rw [nonbarPart_eq_applyMultiplier hf hp]
  simpa [mul_one, add_zero] using
    hb nonzeroMultiplier 1 zero_le_one (show ∀ k, ‖nonzeroMultiplier k‖ ≤ (1 : ℝ) * weight k ^ 0 by
        intro k
        by_cases hk : k = 0 <;> simp [hk]) f S C hf hp hC (by simpa [add_zero] using h)

omit [FiniteDimensional ℝ P] [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem nonbarPart_preserves_parameter_support f (S : Set P)
    (hs : ∀ p, p ∉ S → ∀ Y, f (p, Y) = 0) :
    ∀ p, p ∉ S → ∀ Y, nonbarPart f (p, Y) = 0 := by
  intro p hp Y
  rw [nonbarPart, hs p hp Y, mean_eq_integral]
  simp [hs p hp, intervalIntegral.integral_zero, sub_zero]

end FiniteDimensional
end NavierStokes.SmoothFamilyTorusInverse
