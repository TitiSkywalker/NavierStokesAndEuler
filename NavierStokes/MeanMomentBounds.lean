module

public import NavierStokes.IntegratedMeanBalances
public import Aesop.BuiltinRules
public import Batteries.Tactic.Init
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Init.TacticsExtra
public import NavierStokes.PressureStream
public import NavierStokes.SmoothParameterIntegral
public import NavierStokes.WeightedRadialPrimitive

@[expose] public section

/-!
# Actual slow moments of flat weighted mean fields

The two-edge weight absorbs every fixed inverse-edge polynomial.  Consequently
the actual derivatives of a supported mean field have global band bounds.
Finite torus averaging and radial integration preserve these bounds.  All
derivatives in this file are `iteratedFDeriv` of the actual integral.
-/

namespace NavierStokes.MeanMomentBounds

noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Topology Interval BigOperators
open WeightedClasses WeightedRadialPrimitive

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ D] [NormedSpace ℝ E] in
theorem supported_zero_outside_open {a b} {f : ℝ × D → E}
    (hf : Continuous f) (hs : RadialAlias.RadiallySupported a b f)
    {x} (hx : x.1 ∉ Ioo a b) : f x = 0 := by
  have hB : Continuous (fun r => f (r, x.2)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hA : support (fun r => f (r, x.2)) ⊆ Icc a b := fun r hr => hs hr
  by_contra hn
  exact hx ((show support (fun r => f (r, x.2)) ⊆ Ioo a b by simpa [interior_Icc] using hB.isOpen_support.subset_interior_iff.2 hA) hn)

/-- Exact higher chain rule for an affine map. -/
theorem iteratedFDeriv_affine (L : D →L[ℝ] E) v {f : E → F}
    (hf : ContDiff ℝ ∞ f) j x :
    iteratedFDeriv ℝ j (fun y => f (L y + v)) x =
      (iteratedFDeriv ℝ j f (L x + v)).compContinuousLinearMap (fun _ => L) := by
  simpa [comp_def, iteratedFDeriv_comp_add_right] using (L.iteratedFDeriv_comp_right (hf.comp (contDiff_id.add contDiff_const) : ContDiff ℝ ∞ (fun y => f (y + v))) x
      (show (j : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))

theorem norm_iteratedFDeriv_affine_le (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    v {f : E → F} (hf : ContDiff ℝ ∞ f) j x :
    ‖iteratedFDeriv ℝ j (fun y => f (L y + v)) x‖ ≤
      ‖iteratedFDeriv ℝ j f (L x + v)‖ := by
  rw [iteratedFDeriv_affine L v hf]
  refine ((iteratedFDeriv ℝ j f (L x + v)).norm_compContinuousLinearMap_le _).trans ?_
  simp [Finset.prod_const, Finset.card_univ]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)

/-- The unweighted slow strip keeps precisely the same band scales. -/
noncomputable def slowStripData (ε S : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hS : ∀ n, 1 ≤ S n) :
    StripData D where
  domain := univ
  isOpen_domain := isOpen_univ
  epsilon := ε
  epsilon_pos := hε
  epsilon_le_one := hεone
  slow := S
  one_le_slow := hS
  delta := fun _ => 1
  delta_pos := fun _ _ => zero_lt_one
  zeta := fun _ => 1
  zeta_smooth := contDiffOn_const
  zeta_nonneg := fun _ _ => zero_le_one

section AffineAverage

variable [CompleteSpace F]

/-- A finite affine average; coordinate projections and torus insertion are
special cases. -/
noncomputable def affineAverage (L : D →L[ℝ] E) (v : E) (a b : ℝ) (f : E → F) (x : D) : F :=
  ∫ t in a..b, f (L x + t • v)

theorem affineAverage_contDiff (L : D →L[ℝ] E) v a b {f : E → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (affineAverage L v a b f) := TransportPrimitive.parameterIntegral_contDiff
    (g := fun q : D × ℝ => f (L q.1 + q.2 • v))
    (hf.comp ((L.contDiff.comp contDiff_fst).add (contDiff_snd.smul contDiff_const))) a b

end AffineAverage

section Torus

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def eraseAuxX : PressureStream.Lift P →L[ℝ] PressureStream.Lift P where
  toFun x := (x.1, (x.2.1, (0, x.2.2.2)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_const.prodMk continuous_snd.snd.snd))

noncomputable def eraseAuxY : PressureStream.Lift P →L[ℝ] PressureStream.Lift P where
  toFun x := (x.1, (x.2.1, (x.2.2.1, 0)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.fst.prodMk continuous_const))

theorem norm_eraseAuxX_le : ‖eraseAuxX (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1, (x.2.1, (0, x.2.2.2)))‖ ≤ 1 * ‖x‖
  simp only [one_mul, Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (norm_nonneg _) le_rfl))

theorem norm_eraseAuxY_le : ‖eraseAuxY (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(x.1, (x.2.1, (x.2.2.1, 0)))‖ ≤ 1 * ‖x‖
  simp only [one_mul, Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _)))

noncomputable def auxX : PressureStream.Lift P := (0, (0, (1, 0)))
noncomputable def auxY : PressureStream.Lift P := (0, (0, (0, 1)))

@[simp] theorem eraseAuxX_add_smul (x : PressureStream.Lift P) t :
    eraseAuxX x + t • auxX = (x.1, (x.2.1, (t, x.2.2.2))) := by
  ext <;> simp [eraseAuxX, auxX]

@[simp] theorem eraseAuxY_add_smul (x : PressureStream.Lift P) t :
    eraseAuxY x + t • auxY = (x.1, (x.2.1, (x.2.2.1, t))) := by
  ext <;> simp [eraseAuxY, auxY]

noncomputable def liftedTorusAverage (f : PressureStream.Lift P → ℝ)
    (x : PressureStream.Lift P) : ℝ := PressureStream.torusAverage f (x.1, x.2.1)

theorem liftedTorusAverage_eq_affine (f : PressureStream.Lift P → ℝ) :
    liftedTorusAverage f = affineAverage eraseAuxY auxY 0 1
      (affineAverage eraseAuxX auxX 0 1 f) := by
  funext x
  simp [affineAverage, eraseAuxY_add_smul, eraseAuxX_add_smul,
    liftedTorusAverage, PressureStream.torusAverage, PressureStream.torusInner]

theorem liftedTorusAverage_contDiff {f : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (liftedTorusAverage f) :=
  (PressureStream.torusAverage_contDiff hf).comp (contDiff_fst.prodMk contDiff_snd.fst)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem liftedTorusAverage_supported {a b} {f : PressureStream.Lift P → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (liftedTorusAverage f) := by
  intro x hx
  exact PressureStream.torusAverage_supported hs hx

end Torus

section RadialIntegral

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem totalIntegral_zero_eq (f : ℝ × D → E) x :
    TransportPrimitive.totalIntegral 0 0 f x = ∫ r, f (r, x.2) := by
  simp [TransportPrimitive.totalIntegral, TransportPrimitive.shift, zero_mul,
    zero_smul]
  change (∫ u, f (x.1 + u, x.2 + 0)) = _
  simp [add_zero]
  exact integral_add_left_eq_self (μ := volume) (fun r => f (r, x.2)) x.1

end RadialIntegral

section PressureMass

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def liftedPressureMass (f : PressureStream.Lift P → ℝ)
    (x : PressureStream.Lift P) : ℝ := PressureStream.pressureMass f x.2.1

theorem liftedPressureMass_eq (f : PressureStream.Lift P → ℝ) :
    liftedPressureMass f = TransportPrimitive.totalIntegral 0 0 (liftedTorusAverage f) := by
  funext x
  rw [totalIntegral_zero_eq]
  rfl

theorem liftedPressureMass_contDiff {a b} {f : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ ∞ (liftedPressureMass f) :=
  (PressureStream.pressureMass_contDiff hf hs).comp contDiff_snd.fst

noncomputable def insertSlow : P →L[ℝ] PressureStream.Lift P where
  toFun p := (0, (p, (0, 0)))
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp
  cont := continuous_const.prodMk (continuous_id.prodMk continuous_const)

theorem norm_insertSlow_le : ‖insertSlow (P := P)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖((0 : ℝ), (p, ((0 : ℝ), (0 : ℝ))))‖ ≤ 1 * ‖p‖
  simp only [one_mul, Prod.norm_def, norm_zero, max_self,
    max_eq_left (norm_nonneg p), max_eq_right (norm_nonneg p)]
  exact le_rfl

end PressureMass

section WeightedMoments

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem radialCoefficient_unweighted
    {a b cL cR} ha hcL hcR
    ε S hε hεone
    hS {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    UnweightedClass (logStripData (E := P) a b cL cR ha hcL hcR ε S hε hεone hS) 0
      (fun _ x => g x.1) := by
  apply unweighted_of_finiteJetBounds _ _ (hg.comp contDiff_fst).contDiffOn
  intro m
  obtain ⟨C, _, hb⟩ := cutoff_finiteJet_bound (E := P) a b g hg m
  exact ⟨C, fun j hj x hx => hb j hj x ⟨hx.1.le, hx.2.le⟩⟩

noncomputable def radialWeighted (k : ℕ) (f : ℝ × P → ℝ) (x : ℝ × P) : ℝ :=
  x.1 ^ k * f x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The radial power is outside the auxiliary torus average, exactly as in
the pressure and two integrated flux defects. -/
theorem pressureMass_radialWeighted k (f : PressureStream.Lift P → ℝ) p :
    PressureStream.pressureMass (radialWeighted k f) p =
      IntegratedMeanBalances.radialMoment k (PressureStream.torusAverage f) p := by simp [PressureStream.pressureMass, PressureStream.torusAverage, PressureStream.torusInner, radialWeighted, IntegratedMeanBalances.radialMoment, IntegratedMeanBalances.moment, intervalIntegral.integral_const_mul]

end WeightedMoments

end

end NavierStokes.MeanMomentBounds
