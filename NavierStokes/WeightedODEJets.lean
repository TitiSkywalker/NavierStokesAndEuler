module

public import NavierStokes.ViscousPropagator
public import NavierStokes.SmoothPathFamily
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Notation
public import Init.Data.List.OfFn
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Homo.Int
public import Init.Grind.Homo.List
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.NotationExtra
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Data.List.OfFn
open List

@[expose] public section

/-!
# Weighted estimates for actual parameter derivatives of linear ODE solutions

Parameter derivatives are genuine iterated Fréchet derivatives in prescribed
directions. The differentiated Volterra equation gives a triangular system;
the energy estimate, rather than an uncontrolled inverse norm, estimates it.
-/

namespace NavierStokes.WeightedODEJets

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One actual parameter derivative in a fixed direction. -/
noncomputable def directional (f : P → E) (v : P) : P → E :=
  fun p => fderiv ℝ f p v

/-- Successive actual directional Fréchet derivatives. Directions are applied
from the head of the word to its tail; the empty word means order zero. -/
noncomputable def jet (f : P → E) (l : List P) : P → E :=
  l.foldl (fun g v => directional g v) f

@[simp] theorem jet_nil (f : P → E) : jet f [] = f := rfl

@[simp] theorem jet_cons (f : P → E) v l :
    jet f (v :: l) = jet (directional f v) l := rfl

/-- Restricting all directions to the unit ball converts the estimates to
uniform bounds for all mixed parameter derivatives of a given order. -/
def UnitWord (l : List P) : Prop := ∀ v ∈ l, ‖v‖ ≤ 1

omit [NormedSpace ℝ P] in
@[simp] theorem unitWord_nil : UnitWord ([] : List P) := by simp [UnitWord]

omit [NormedSpace ℝ P] in
@[simp] theorem unitWord_cons v (l : List P) :
    UnitWord (v :: l) ↔ ‖v‖ ≤ 1 ∧ UnitWord l := by simp [UnitWord]

theorem contDiffOn_directional {U} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) v :
    ContDiffOn ℝ ∞ (directional f v) U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2.clm_apply contDiffOn_const

theorem directional_congr {U} (hU : IsOpen U) {f g : P → E}
    (heq : EqOn f g U) v : EqOn (directional f v) (directional g v) U := by
  intro p hp
  apply congrArg (fun L : P →L[ℝ] E => L v)
  apply EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hp] with q hq
  exact heq hq

theorem jet_congr {U} (hU : IsOpen U) {f g : P → E}
    (heq : EqOn f g U) l : EqOn (jet f l) (jet g l) U := by
  induction l generalizing f g with
  | nil => exact heq
  | cons v l ih => exact ih (directional_congr hU heq v)

theorem directional_add {U} (hU : IsOpen U) {f g : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) v :
    EqOn (directional (fun p => f p + g p) v)
      (fun p => directional f v p + directional g v p) U := by
  intro p hp
  exact congrArg (fun L => L v)
    (fderiv_fun_add (((hf p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) (((hg p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)))

theorem jet_add {U} (hU : IsOpen U) {f g : P → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) l :
    EqOn (jet (fun p => f p + g p) l) (fun p => jet f l p + jet g l p) U := by
  induction l generalizing f g with
  | nil => intro p hp; rfl
  | cons v l ih =>
    exact (jet_congr hU (directional_add hU hf hg v) l).trans
      (ih (contDiffOn_directional hU hf v) (contDiffOn_directional hU hg v))

theorem directional_clm {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (v : P) :
    EqOn (directional (fun p => L (f p)) v) (fun p => L (directional f v p)) U := by
  intro p hp
  exact congrArg (fun M => M v) (L.hasFDerivAt.comp p (((hf p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv

theorem jet_clm {U} (hU : IsOpen U) {f}
    (hf : ContDiffOn ℝ ∞ f U) (L : E →L[ℝ] F) (l : List P) :
    EqOn (jet (fun p => L (f p)) l) (fun p => L (jet f l p)) U := by
  induction l generalizing f with
  | nil => intro p hp; rfl
  | cons v l ih =>
    exact (jet_congr hU (directional_clm hU hf L v) l).trans
      (ih (contDiffOn_directional hU hf v))

/-- The word formulation is exactly Mathlib's iterated Fréchet derivative,
with the reversal dictated by its convention for the order of arguments. -/
theorem jet_ofFn_reverse {U} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) n v {p} (hp : p ∈ U) :
    jet f (ofFn v).reverse p = iteratedFDeriv ℝ n f p v := by
  induction n generalizing f with
  | zero => simp [jet]
  | succ n ih =>
    rw [ofFn_succ', concat_eq_append, reverse_concat, jet_cons]
    rw [ih (contDiffOn_directional hU hf (v (Fin.last n))) (fun i => v i.castSucc)]
    rw [iteratedFDeriv_succ_apply_right]
    have hh := iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf |>.2)
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n) hp
      (u := v (Fin.last n)) (m := Fin.init v)
    simp [iteratedFDerivWithin_of_isOpen n hU hp] at hh
    exact hh

/-- A bound for the ordinary multilinear derivative controls every word of
unit directions, including the empty word. -/
theorem norm_jet_le_iteratedFDeriv {U} (hU : IsOpen U) {f : P → E}
    (hf : ContDiffOn ℝ ∞ f U) l {p} (hp : p ∈ U) (hl : UnitWord l) :
    ‖jet f l p‖ ≤ ‖iteratedFDeriv ℝ l.length f p‖ := by
  have hA := (iteratedFDeriv ℝ l.reverse.length f p).unit_le_opNorm (show ‖l.reverse.get‖ ≤ 1 by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      intro i
      exact hl _ (mem_reverse.1 (l.reverse.get_mem i)))
  rw [← jet_ofFn_reverse hU hf l.reverse.length l.reverse.get hp] at hA
  exact (show ‖jet f l p‖ ≤ ‖iteratedFDeriv ℝ l.reverse.length f p‖ by simpa only [ofFn_get, reverse_reverse] using hA).trans_eq (congrArg (fun k => ‖iteratedFDeriv ℝ k f p‖)
    (show l.reverse.length = l.length from length_reverse))

/-- Unit-direction bounds control the full multilinear norm, also at order zero. -/
theorem multilinear_norm_le_of_unit {n} (T : P [×n]→L[ℝ] E)
    {B} (hB : 0 ≤ B)
    (hT : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖T v‖ ≤ B) : ‖T‖ ≤ B := by
  apply T.opNorm_le_bound hB
  intro v
  let w : Fin n → P := fun i => ‖v i‖⁻¹ • v i
  have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (fun i _ => norm_nonneg _)
  calc
    ‖T v‖ = ‖(∏ i, ‖v i‖) • T w‖ := by rw [← T.map_smul_univ, (show (fun i => ‖v i‖ • w i) = v by
        funext i
        by_cases hz : v i = 0
        · simp [w, hz]
        · simp [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz)])]
    _ = (∏ i, ‖v i‖) * ‖T w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ (∏ i, ‖v i‖) * B := mul_le_mul_of_nonneg_left (hT w (fun i ↦ show ‖w i‖ ≤ 1 by
        by_cases hz : v i = 0
        · simp [w, hz]
        · simp [w, norm_smul,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])) hp
    _ = B * ∏ i, ‖v i‖ := mul_comm _ _

section Products

open ParametricODE

variable {a b : ℝ}

/-- The full Leibniz expansion, retaining ordered differentiation and therefore
automatically retaining every mixed-term multiplicity. -/
noncomputable def productJet (A : P → Coefficient a b E) (u : P → Curve a b E)
    (l : List P) : P → Curve a b E :=
  (List.rec
    (motive := fun _ =>
      (P → Coefficient a b E) → (P → Curve a b E) → P → Curve a b E)
    (fun B z p => applyCoefficient (B p) (z p))
    (fun v _ rec B z p => rec (directional B v) z p + rec B (directional z v) p) l) A u

/-- The proper Leibniz terms: at least one derivative hits the coefficient,
so every solution derivative in this expression has strictly lower order. -/
noncomputable def crossJet (A : P → Coefficient a b E) (u : P → Curve a b E)
    (l : List P) : P → Curve a b E :=
  (List.rec
    (motive := fun _ =>
      (P → Coefficient a b E) → (P → Curve a b E) → P → Curve a b E)
    (fun _ _ _ => 0)
    (fun v tail rec B z p => productJet (directional B v) z tail p +
      rec B (directional z v) p) l) A u

theorem productJet_split A (u : P → Curve a b E)
    l p :
    productJet A u l p = applyCoefficient (A p) (jet u l p) + crossJet A u l p := by
  induction l generalizing A u with
  | nil => simp [productJet, crossJet]
  | cons v l ih =>
    change productJet (directional A v) u l p + productJet A (directional u v) l p =
      applyCoefficient (A p) (jet (directional u v) l p) +
        (productJet (directional A v) u l p + crossJet A (directional u v) l p)
    rw [ih A (directional u v)]
    abel

theorem directional_product {U} (hU : IsOpen U)
    {A} {u : P → Curve a b E}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) v :
    EqOn (directional (fun p => applyCoefficient (A p) (u p)) v)
      (fun p => applyCoefficient (directional A v p) (u p) +
        applyCoefficient (A p) (directional u v p)) U := by
  intro p hp
  have h := congrArg (fun M => M v)
    ((HasFDerivAt.comp (𝕜 := ℝ) (E := P) (F := Coefficient a b E)
        (G := Curve a b E →L[ℝ] Curve a b E) p (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
            (E := Coefficient a b E) (F := Curve a b E →L[ℝ] Curve a b E)
            (coefficientAction (E := E)) : HasFDerivAt (coefficientAction (E := E) (a := a) (b := b))
      (coefficientAction (E := E)) (A p)) (((hA p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt : HasFDerivAt
      (fun q => coefficientAction (E := E) (A q))
      ((coefficientAction (E := E)).comp (fderiv ℝ A p)) p).clm_apply (((hu p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  simp [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at h
  convert! h using 1 ; apply add_comm

theorem jet_product {U} (hU : IsOpen U)
    {A} {u : P → Curve a b E}
    (hA : ContDiffOn ℝ ∞ A U) (hu : ContDiffOn ℝ ∞ u U) l :
    EqOn (jet (fun p => applyCoefficient (A p) (u p)) l) (productJet A u l) U := by
  induction l generalizing A u with
  | nil => intro p hp; rfl
  | cons v l ih =>
    have hdA := contDiffOn_directional hU hA v
    have hdu := contDiffOn_directional hU hu v
    have hB : ContDiff ℝ ∞ (coefficientAction (E := E) (a := a) (b := b)) := by
      apply (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := Coefficient a b E) (F := Curve a b E →L[ℝ] Curve a b E)
        (coefficientAction (E := E)))
    intro p hp
    calc
      jet (fun p => applyCoefficient (A p) (u p)) (v :: l) p =
          jet (fun p => applyCoefficient (directional A v p) (u p) +
            applyCoefficient (A p) (directional u v p)) l p :=
        jet_congr hU (directional_product hU hA hu v) l hp
      _ = jet (fun p => applyCoefficient (directional A v p) (u p)) l p +
          jet (fun p => applyCoefficient (A p) (directional u v p)) l p :=
        jet_add hU ((hB.comp_contDiffOn hdA).clm_apply hu : ContDiffOn ℝ ∞ (fun p => applyCoefficient (directional A v p) (u p)) U) ((hB.comp_contDiffOn hA).clm_apply hdu : ContDiffOn ℝ ∞ (fun p => applyCoefficient (A p) (directional u v p)) U) l hp
      _ = productJet A u (v :: l) p := by
        rw [ih hdA hu hp, ih hA hdu hp]
        rfl

/-- Every term in the full Leibniz expansion has the product estimate. There
are `2^length` ordered choices of which factor receives each derivative. -/
theorem norm_productJet_le
    (A : P → Coefficient a b E) (u : P → Curve a b E) l
    p t {M B} (hM : 0 ≤ M) (_hB : 0 ≤ B)
    (hA : ∀ k, k.length ≤ l.length → UnitWord k → ‖jet A k p t‖ ≤ M)
    (hu : ∀ k, k.length ≤ l.length → UnitWord k → ‖jet u k p t‖ ≤ B)
    (hl : UnitWord l) :
    ‖productJet A u l p t‖ ≤ (2 : ℝ) ^ l.length * M * B := by
  induction l generalizing A u with
  | nil =>
    change ‖A p t (u p t)‖ ≤ 2 ^ 0 * M * B
    simpa [pow_zero, one_mul] using
      ((A p t).le_opNorm (u p t)).trans
        (mul_le_mul (hA [] le_rfl unitWord_nil) (hu [] le_rfl unitWord_nil)
          (norm_nonneg _) hM)
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := unitWord_cons v l |>.1 hl
    have hDA (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet (directional A v) k p t‖ ≤ M :=
      hA (v :: k) (by simpa using hk) ((unitWord_cons v k).2 ⟨hv, hku⟩)
    have hDu (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet (directional u v) k p t‖ ≤ B :=
      hu (v :: k) (by simpa using hk) ((unitWord_cons v k).2 ⟨hv, hku⟩)
    have hA0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet A k p t‖ ≤ M := hA k (by simp [length_cons]; omega) hku
    have hu0 (k : List P) (hk : k.length ≤ l.length) (hku : UnitWord k) :
        ‖jet u k p t‖ ≤ B := hu k (by simp [length_cons]; omega) hku
    change ‖productJet (directional A v) u l p t + productJet A (directional u v) l p t‖ ≤ _
    calc
      _ ≤ ‖productJet (directional A v) u l p t‖ +
          ‖productJet A (directional u v) l p t‖ := norm_add_le _ _
      _ ≤ 2 ^ l.length * M * B + 2 ^ l.length * M * B :=
        add_le_add (ih _ _ hDA hu0 hl) (ih _ _ hA0 hDu hl)
      _ = _ := by simp [length_cons, pow_succ]; ring

/-- The proper Leibniz expansion only requires solution jets of strictly lower
order. This is the triangular property used by the weighted induction. -/
theorem norm_crossJet_le
    (A : P → Coefficient a b E) (u : P → Curve a b E) l
    p t {M B} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hA : ∀ k, k.length ≤ l.length → UnitWord k → ‖jet A k p t‖ ≤ M)
    (hu : ∀ k, k.length < l.length → UnitWord k → ‖jet u k p t‖ ≤ B)
    (hl : UnitWord l) :
    ‖crossJet A u l p t‖ ≤ (2 : ℝ) ^ l.length * M * B := by
  induction l generalizing A u with
  | nil => simpa [crossJet] using mul_nonneg hM hB
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := unitWord_cons v l |>.1 hl
    change ‖productJet (directional A v) u l p t + crossJet A (directional u v) l p t‖ ≤ _
    calc
      _ ≤ ‖productJet (directional A v) u l p t‖ +
          ‖crossJet A (directional u v) l p t‖ := norm_add_le _ _
      _ ≤ 2 ^ l.length * M * B + 2 ^ l.length * M * B :=
        add_le_add (norm_productJet_le _ _ _ _ _ hM hB (fun k hk hku ↦ ((hA (v :: k) (by simpa using hk) ((unitWord_cons v k).2 ⟨hv, hku⟩)) : ‖jet (directional A v) k p t‖ ≤ M)) (fun k hk hku ↦ ((hu k (by simp [length_cons]; omega) hku) : ‖jet u k p t‖ ≤ B)) hl) (ih _ _ (fun k hk hku ↦ ((hA k (by simp [length_cons]; omega) hku) : ‖jet A k p t‖ ≤ M)) (fun k hk hku ↦ ((hu (v :: k) (by simpa using hk) ((unitWord_cons v k).2 ⟨hv, hku⟩)) : ‖jet (directional u v) k p t‖ ≤ B)) hl)
      _ = _ := by simp [length_cons, pow_succ]; ring

/-- The actual inhomogeneity of the differentiated equation. -/
noncomputable def jetSource (A : P → Coefficient a b E) (f u : P → Curve a b E)
    (l : List P) (p : P) : Curve a b E := jet f l p + crossJet A u l p

variable [CompleteSpace E]

/-- Every actual parameter jet of the constructed solution is itself the
constructed solution of the corresponding triangular variational equation.
No existence or smoothness of solution jets is assumed. -/
theorem jet_solution_eq_solution hab {U} (hU : IsOpen U)
    A x₀ (f : P → Curve a b E)
    (hA : ContDiffOn ℝ ∞ A U) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) l {p} (hp : p ∈ U) :
    jet (fun q => solution hab (A q) (x₀ q) (f q)) l p =
      solution hab (A p) (jet x₀ l p)
        (jetSource A f (fun q => solution hab (A q) (x₀ q) (f q)) l p) := by
  let u : P → Curve a b E := fun q => solution hab (A q) (x₀ q) (f q)
  have hu : ContDiffOn ℝ ∞ u U := contDiffOn_solution_family hab A x₀ f hA hx₀ hf
  have hAu : ContDiffOn ℝ ∞ (fun q => applyCoefficient (A q) (u q)) U := by
                                          apply (((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
                                              (E := Coefficient a b E) (F := Curve a b E →L[ℝ] Curve a b E)
                                              (coefficientAction (E := E)) : ContDiff ℝ ∞ (coefficientAction (E := E) (a := a) (b := b))).comp_contDiffOn hA).clm_apply hu)
  have hj : jet u l p = constantCurve (jet x₀ l p) +
      integrator hab (applyCoefficient (A p) (jet u l p) + jetSource A f u l p) := by
    calc
      jet u l p = jet
          (fun q => constantCurve (x₀ q) + integrator hab (applyCoefficient (A q) (u q) + f q)) l p :=
        jet_congr hU (fun q _ => solution_integralEquation hab (A q) (x₀ q) (f q) : EqOn u
      (fun q => constantCurve (x₀ q) + integrator hab (applyCoefficient (A q) (u q) + f q)) U) l hp
      _ = jet (fun q => constantCurve (x₀ q)) l p +
          jet (fun q => integrator hab (applyCoefficient (A q) (u q) + f q)) l p :=
        jet_add hU ((constantCurve (E := E)).contDiff.comp_contDiffOn hx₀ : ContDiffOn ℝ ∞ (fun q => (constantCurve (a := a) (b := b)) (x₀ q)) U) ((integrator (E := E) hab).contDiff.comp_contDiffOn (hAu.add hf) : ContDiffOn ℝ ∞
      (fun q => integrator hab (applyCoefficient (A q) (u q) + f q)) U) l hp
      _ = constantCurve (jet x₀ l p) +
          integrator hab (jet (fun q => applyCoefficient (A q) (u q) + f q) l p) := by
        rw [jet_clm hU hx₀ (constantCurve (E := E)) l hp,
          jet_clm hU (hAu.add hf) (integrator (E := E) hab) l hp]
      _ = constantCurve (jet x₀ l p) +
          integrator hab (applyCoefficient (A p) (jet u l p) + jetSource A f u l p) := by
        rw [jet_add hU hAu hf l hp]
        dsimp
        rw [jet_product hU hA hu l hp, productJet_split]
        congr 2
        unfold jetSource
        abel
  change jet u l p = (equationOperator hab (A p)).inverse
    (constantCurve (jet x₀ l p) + integrator hab (jetSource A f u l p))
  symm
  apply (equationOperator_isInvertible hab (A p)).inverse_apply_eq.2
  change constantCurve (jet x₀ l p) + integrator hab (jetSource A f u l p) =
    jet u l p - integrator hab (applyCoefficient (A p) (jet u l p))
  rw [(integrator hab).map_add] at hj
  exact (eq_sub_iff_add_eq.2 (by simpa [add_assoc, add_comm, add_left_comm] using hj.symm))

end Products

section Weighted

open ParametricODE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : ℝ}

/-- The constructed solution retains a positive reference envelope. A uniform
bound for the error exponential gives a factor linear in the slot length.
The estimate follows from the proved energy inequality for the actual ODE. -/
theorem norm_solution_le_envelope hab
    (A : Coefficient a b H) x₀ (f : Curve a b H)
    (rate W : ℝ → ℝ) {μ C X F₀} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t, ∀ x, ⟪x, A t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ C) (hX : 0 ≤ X) (hF : 0 ≤ F₀)
    (hx₀ : ‖x₀‖ ≤ X * W a) (hf : ∀ t, ‖f t‖ ≤ F₀ * W t)
    t :
    ‖solution hab A x₀ f t‖ ≤ C * (X + (b - a) * F₀) * W t := by
  let u : Curve a b H := solution hab A x₀ f
  have hcq : Continuous (fun s => ‖extend hab f s‖ / W s) :=
    (continuous_extend hab f).norm.div (continuous_iff_continuousAt.2 fun s => (hdW s).continuousAt : Continuous W) (fun s => ne_of_gt (hW s))
  calc
    ‖solution hab A x₀ f t‖ ≤ Real.exp (μ * ((t : ℝ) - a)) * W t *
        (‖extend hab u a‖ / W a + ∫ s in a..(t : ℝ), ‖extend hab f s‖ / W s) := by
      simpa [extend_coe, u] using (ViscousPropagator.norm_le_envelope_mul_integral_on (extend hab A)
          rate W hμ hW hdW (continuous_extend hab u).continuousOn
          (continuous_extend hab f).continuousOn (fun s hs ↦ show HasDerivWithinAt (extend hab u)
              (extend hab A s (extend hab u s) + extend hab f s) (Ici s) s by
              have hA := Ico_subset_Icc_self hs
              simpa [u, ParametricODE.extend, projIcc_of_mem hab hA] using ((solution_hasDerivWithinAt hab A x₀ f ⟨s, hA⟩).mono_of_mem_nhdsWithin
                  (Icc_mem_nhdsGE_of_mem hs))) (fun s hs x ↦ show ⟪x, extend hab A s x⟫_ℝ ≤ (rate s + μ) * ‖x‖ ^ 2 by
              simpa [ParametricODE.extend, projIcc_of_mem hab (Ico_subset_Icc_self hs)]
                using henergy ⟨s, Ico_subset_Icc_self hs⟩ x)) t t.2
    _ ≤ Real.exp (μ * ((t : ℝ) - a)) * W t * (X + (b - a) * F₀) :=
      mul_le_mul_of_nonneg_left (add_le_add (show ‖extend hab u a‖ / W a ≤ X by
          rw [(show extend hab u a = x₀ by
              simpa [ParametricODE.extend, projIcc_of_mem hab (show a ∈ Icc a b from ⟨le_rfl, hab⟩)]
                using solution_initial hab A x₀ f)]
          exact (div_le_iff₀ (hW a)).2 hx₀) (show (∫ s in a..(t : ℝ), ‖extend hab f s‖ / W s) ≤ (b - a) * F₀ by
          calc
            _ ≤ ((t : ℝ) - a) * F₀ := by
              simpa [intervalIntegral.integral_const, smul_eq_mul] using (intervalIntegral.integral_mono_on (μ := volume) t.2.1
                  (hcq.intervalIntegrable a t) (continuous_const.intervalIntegrable a t)
                  (show ∀ s ∈ Icc a (t : ℝ), ‖extend hab f s‖ / W s ≤ F₀ from by
                    intro s hs
                    have hA : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
                    apply (div_le_iff₀ (hW s)).2
                    simpa [ParametricODE.extend, projIcc_of_mem hab hA] using hf ⟨s, hA⟩))
            _ ≤ (b - a) * F₀ := mul_le_mul_of_nonneg_right (sub_le_sub_right t.2.2 a) hF))
        (mul_nonneg (Real.exp_pos _).le (hW t).le)
    _ ≤ C * W t * (X + (b - a) * F₀) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hμ)).trans hC : Real.exp (μ * ((t : ℝ) - a)) ≤ C) (hW t).le) (add_nonneg hX (mul_nonneg (sub_nonneg.2 hab) hF) : 0 ≤ X + (b - a) * F₀)
    _ = C * (X + (b - a) * F₀) * W t := by ring

/-- A finite-order weighted estimate for every actual mixed parameter jet.
Only input jets are bounded in the hypotheses. The factor multiplying each
successive derivative is polynomial in the slot length and coefficient bound. -/
theorem norm_jet_solution_le hab {U} (hU : IsOpen U)
    (A : P → Coefficient a b H) x₀ (f : P → Curve a b H)
    (hA : ContDiffOn ℝ ∞ A U) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) {p} (hp : p ∈ U)
    (rate W : ℝ → ℝ) {μ C M X F₀} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t, ∀ x, ⟪x, A p t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ C) (hM : 0 ≤ M) (hX : 0 ≤ X) (hF : 0 ≤ F₀)
    N
    (hAj : ∀ l, l.length ≤ N → UnitWord l → ∀ t, ‖jet A l p t‖ ≤ M)
    (hxj : ∀ l, l.length ≤ N → UnitWord l → ‖jet x₀ l p‖ ≤ X * W a)
    (hfj : ∀ l, l.length ≤ N → UnitWord l → ∀ t,
      ‖jet f l p t‖ ≤ F₀ * W t)
    l (hlN : l.length ≤ N) (hl : UnitWord l) t :
    ‖jet (fun q => solution hab (A q) (x₀ q) (f q)) l p t‖ ≤
      C * (X + (b - a) * F₀) * (1 + C * (b - a) * ((2 : ℝ) ^ N * M)) ^ l.length * W t := by
  let u : P → Curve a b H := fun q => solution hab (A q) (x₀ q) (f q)
  let L := b - a
  let B₀ := C * (X + L * F₀)
  let K := (2 : ℝ) ^ N * M
  let Q := 1 + C * L * K
  have hL : 0 ≤ L := sub_nonneg.2 hab
  have hC0 : 0 ≤ C := (Real.exp_pos _).le.trans hC
  have hB : 0 ≤ B₀ := mul_nonneg hC0 (add_nonneg hX (mul_nonneg hL hF))
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC0 hL) (mul_nonneg (pow_nonneg (by norm_num) _) hM : 0 ≤ K))
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  exact (show ∀ n, n ≤ N → ∀ k, k.length = n → UnitWord k →
      ∀ s, ‖jet u k p s‖ ≤ B₀ * Q ^ n * W s by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn k hk hku s
        cases n with
        | zero =>
          have hk0 : k = [] := length_eq_zero_iff.1 hk
          subst k
          simpa [jet_nil, pow_zero, mul_one, B₀, L, u] using (norm_solution_le_envelope hab (A p) (x₀ p) (f p) rate W hμ hW hdW
              henergy hC hX hF (hxj [] (by simp) unitWord_nil)
              (hfj [] (by simp) unitWord_nil) s)
        | succ n =>
          calc
            ‖jet u k p s‖ = ‖solution hab (A p) (jet x₀ k p) (jetSource A f u k p) s‖ := by
              rw [jet_solution_eq_solution hab hU A x₀ f hA hx₀ hf k hp]
            _ ≤ C * (X + L * (F₀ + K * B₀ * Q ^ n)) * W s := (norm_solution_le_envelope hab (A p) (jet x₀ k p) (jetSource A f u k p)
                rate W hμ hW hdW henergy hC hX (show 0 ≤ F₀ + K * B₀ * Q ^ n by positivity) (hxj k (by omega) hku) (fun z ↦ show ‖jetSource A f u k p z‖ ≤ (F₀ + K * B₀ * Q ^ n) * W z by
                    have hD := norm_crossJet_le A u k p z hM
                      (mul_nonneg (mul_nonneg hB (pow_nonneg hQ0 _)) (hW z).le)
                      (fun r hr hru ↦ ((hAj r (by omega) hru z) : ‖jet A r p z‖ ≤ M)) (fun r hr hru => (fun r (hr : r.length < k.length) (hru : UnitWord r)
              z ↦ show ‖jet u r p z‖ ≤ B₀ * Q ^ n * W z by
                          have hrn : r.length ≤ n := by omega
                          exact (ih r.length (by omega) (hrn.trans (Nat.le_of_succ_le hn)) r rfl hru z).trans (mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hrn) hB) (hW z).le)) r hr hru z) hku
                    calc
                      ‖jetSource A f u k p z‖ ≤ ‖jet f k p z‖ + ‖crossJet A u k p z‖ := norm_add_le _ _
                      _ ≤ F₀ * W z + (2 : ℝ) ^ k.length * M * (B₀ * Q ^ n * W z) :=
                        add_le_add (hfj k (by omega) hku z) hD
                      _ ≤ F₀ * W z + (2 : ℝ) ^ N * M * (B₀ * Q ^ n * W z) := add_le_add_right (mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ k.length ≤ (2 : ℝ) ^ N) hM)
                          (mul_nonneg (mul_nonneg hB (pow_nonneg hQ0 _)) (hW z).le)) _
                      _ = (F₀ + K * B₀ * Q ^ n) * W z := by dsimp [K]; ring) s)
            _ ≤ B₀ * Q ^ (n + 1) * W s := mul_le_mul_of_nonneg_right (show C * (X + L * (F₀ + K * B₀ * Q ^ n)) ≤ B₀ * Q ^ (n + 1) by
                calc
                  _ = B₀ + (C * L * K) * (B₀ * Q ^ n) := by dsimp [B₀]; ring
                  _ ≤ B₀ * Q ^ n + (C * L * K) * (B₀ * Q ^ n) := add_le_add_left (show B₀ ≤ B₀ * Q ^ n by simpa [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hQ) hB) _
                  _ = B₀ * Q ^ (n + 1) := by rw [pow_succ]; dsimp [Q]; ring) (hW s).le) l.length hlN l rfl hl t

/-- Explicit polynomial bookkeeping. The nonnegative factor `w` appears only
once and is therefore preserved by every fixed differentiation order. -/
theorem amplitude_le_polynomial {S K w L} (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hw : 0 ≤ w) (hL : 0 ≤ L) (hLS : L ≤ K * S) m N n :
    K * (w * K * S ^ m + L * (w * K * S ^ m)) *
        (1 + K * L * ((2 : ℝ) ^ N * (K * S ^ m))) ^ n ≤
      w * ((2 : ℝ) ^ (N + 1) * K ^ 3) ^ (n + 1) * S ^ ((m + 1) * (n + 1)) := by
  let T := S ^ (m + 1)
  let D := (2 : ℝ) ^ (N + 1) * K ^ 3
  let B := K * (w * K * S ^ m + L * (w * K * S ^ m))
  let Q := 1 + K * L * ((2 : ℝ) ^ N * (K * S ^ m))
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hT : 1 ≤ T := one_le_pow₀ hS
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hKS : 1 ≤ K * S := one_le_mul_of_one_le_of_one_le hK hS
  have hA : (2 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
    simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ N + 1 by omega)
  have hB : 1 ≤ (2 : ℝ) ^ N * K ^ 3 * T :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        (one_le_pow₀ hK)) hT
  calc
    B * Q ^ n ≤ (w * D * T) * (D * T) ^ n :=
      mul_le_mul (show B ≤ w * D * T by
          calc
            B = (w * K ^ 2 * S ^ m) * (1 + L) := by dsimp [B]; ring
            _ ≤ (w * K ^ 2 * S ^ m) * (2 * K * S) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = w * (2 * K ^ 3) * T := by dsimp [T]; rw [pow_succ]; ring
            _ ≤ w * D * T := by dsimp [D]; gcongr) (pow_le_pow_left₀ hQ0 (show Q ≤ D * T by
          calc
            Q ≤ 1 + K * (K * S) * ((2 : ℝ) ^ N * (K * S ^ m)) := by dsimp [Q]; gcongr
            _ = 1 + (2 : ℝ) ^ N * K ^ 3 * T := by dsimp [T]; rw [pow_succ]; ring
            _ ≤ 2 * ((2 : ℝ) ^ N * K ^ 3 * T) := by linarith
            _ = D * T := by dsimp [D]; rw [pow_succ]; ring) n) (pow_nonneg hQ0 _) (by positivity)
    _ = w * D ^ (n + 1) * T ^ (n + 1) := by
      rw [mul_pow]
      simp [pow_succ]
      ring
    _ = w * D ^ (n + 1) * S ^ ((m + 1) * (n + 1)) := by dsimp [T]; rw [pow_mul]

/-- A concrete slot-polynomial estimate. `w` may be a small-scale power times
a slow-variable weight; no loss of its power occurs in the induction. -/
theorem norm_jet_solution_le_polynomial hab {U} (hU : IsOpen U)
    (A : P → Coefficient a b H) x₀ (f : P → Curve a b H)
    (hA : ContDiffOn ℝ ∞ A U) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f U) {p} (hp : p ∈ U)
    (rate W : ℝ → ℝ) {μ S K w} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t, ∀ x, ⟪x, A p t x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ K) (hS : 1 ≤ S) (hK : 1 ≤ K) (hw : 0 ≤ w)
    (hslot : b - a ≤ K * S) m N
    (hAj : ∀ l, l.length ≤ N → UnitWord l → ∀ t,
      ‖jet A l p t‖ ≤ K * S ^ m)
    (hxj : ∀ l, l.length ≤ N → UnitWord l → ‖jet x₀ l p‖ ≤ w * K * S ^ m * W a)
    (hfj : ∀ l, l.length ≤ N → UnitWord l → ∀ t,
      ‖jet f l p t‖ ≤ w * K * S ^ m * W t)
    l (hlN : l.length ≤ N) (hl : UnitWord l) t :
    ‖jet (fun q => solution hab (A q) (x₀ q) (f q)) l p t‖ ≤
      w * ((2 : ℝ) ^ (N + 1) * K ^ 3) ^ (l.length + 1) *
        S ^ ((m + 1) * (l.length + 1)) * W t := by
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hF : 0 ≤ w * K * S ^ m := by positivity
  exact (norm_jet_solution_le hab hU A x₀ f hA hx₀ hf hp rate W hμ hW hdW henergy
    hC (show 0 ≤ K * S ^ m by positivity) hF hF N hAj hxj hfj l hlN hl t).trans
      (mul_le_mul_of_nonneg_right
        (amplitude_le_polynomial hS hK hw (sub_nonneg.2 hab) hslot m N l.length) (hW t).le)

end Weighted

section Joint

open ParametricODE SmoothPathFamily

universe u

variable {Q G : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ}

/-- Actual directional path jets evaluate to the corresponding jets of the
jointly supplied coefficient or source at each time. -/
theorem jet_pathFamily_apply U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : Q × ℝ → G) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p} (hp : p ∈ U) l t :
    jet (pathFamily (a := a) (b := b) F) l p t = jet (fun q => F (q, t)) l p := (jet_clm hU (contDiffOn_pathFamily_of_joint U V hU hV hI F hF) (ContinuousMap.evalCLM ℝ t) l hp).symm.trans (jet_congr hU (show EqOn (fun q => pathFamily (a := a) (b := b) F q t) (fun q => F (q, t)) U by
      intro q hq
      exact pathFamily_apply F q
        (slice_continuous (hF.continuousOn.mono (Set.prod_mono Subset.rfl hI)) hq) t) l hp)

theorem norm_jet_pathFamily_le U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : Q × ℝ → G) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p} (hp : p ∈ U) l (hl : UnitWord l) t :
    ‖jet (pathFamily (a := a) (b := b) F) l p t‖ ≤
      ‖iteratedFDeriv ℝ l.length (fun q => F (q, t)) p‖ := by
  rw [jet_pathFamily_apply U V hU hV hI F hF hp l t]
  apply norm_jet_le_iteratedFDeriv hU _ l hp hl
  exact hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun q hq => ⟨hq, hI t.2⟩)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Jointly smooth physical inputs with polynomial bounds on their actual
Fréchet jets give polynomially bounded jets of the actual ODE solution. The
bound is for the full multilinear norm at each time, retaining the envelope. -/
theorem norm_iteratedFDeriv_odeFamily_le_polynomial hab
    U V (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : Q × ℝ → H →L[ℝ] H) x₀ f
    (hA : ContDiffOn ℝ ∞ A (U ×ˢ V)) (hx₀ : ContDiffOn ℝ ∞ x₀ U)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {p} (hp : p ∈ U)
    (rate W : ℝ → ℝ) {μ S K w} (hμ : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t : Icc a b, ∀ x, ⟪x, A (p, t) x⟫_ℝ ≤ (rate t + μ) * ‖x‖ ^ 2)
    (hC : Real.exp (μ * (b - a)) ≤ K) (hS : 1 ≤ S) (hK : 1 ≤ K) (hw : 0 ≤ w)
    (hslot : b - a ≤ K * S) m N
    (hAj : ∀ j, j ≤ N → ∀ t : Icc a b,
      ‖iteratedFDeriv ℝ j (fun q => A (q, t)) p‖ ≤ K * S ^ m)
    (hxj : ∀ j, j ≤ N → ‖iteratedFDeriv ℝ j x₀ p‖ ≤ w * K * S ^ m * W a)
    (hfj : ∀ j, j ≤ N → ∀ t : Icc a b,
      ‖iteratedFDeriv ℝ j (fun q => f (q, t)) p‖ ≤ w * K * S ^ m * W t)
    n (hn : n ≤ N) (t : Icc a b) :
    ‖iteratedFDeriv ℝ n (odeFamily hab A x₀ f · t) p‖ ≤
      w * ((2 : ℝ) ^ (N + 1) * K ^ 3) ^ (n + 1) * S ^ ((m + 1) * (n + 1)) * W t := by
  let u : Q → Curve a b H := odeFamily hab A x₀ f
  have hu : ContDiffOn ℝ ∞ u U := contDiffOn_odeFamily_of_joint hab U V hU hV hI A x₀ f hA hx₀ hf
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hWt : 0 ≤ W t := (hW t).le
  apply multilinear_norm_le_of_unit _ (by positivity)
  intro v hv
  let l := (ofFn v).reverse
  have hE : l.length = n := by simp [l, length_reverse, length_ofFn]
  have hB := norm_jet_solution_le_polynomial hab hU (pathFamily A) x₀ (pathFamily f)
    (contDiffOn_pathFamily_of_joint U V hU hV hI A hA) hx₀ (contDiffOn_pathFamily_of_joint U V hU hV hI f hf) hp rate W hμ hW hdW (show ∀ z, ∀ x,
      ⟪x, pathFamily (a := a) (b := b) A p z x⟫_ℝ ≤ (rate z + μ) * ‖x‖ ^ 2 by
        intro z x
        rw [pathFamily_apply A p
          (slice_continuous (hA.continuousOn.mono (Set.prod_mono Subset.rfl hI)) hp)]
        exact henergy z x) hC hS hK hw hslot m N (fun l hlN hl z ↦ ((norm_jet_pathFamily_le U V hU hV hI A hA hp l hl z).trans (hAj l.length hlN z) : ‖jet (pathFamily A) l p z‖ ≤ K * S ^ m)) (fun l hlN hl ↦ ((norm_jet_le_iteratedFDeriv hU hx₀ l hp hl).trans (hxj l.length hlN) : ‖jet x₀ l p‖ ≤ w * K * S ^ m * W a)) (fun l hlN hl z ↦ ((norm_jet_pathFamily_le U V hU hV hI f hf hp l hl z).trans (hfj l.length hlN z) : ‖jet (pathFamily f) l p z‖ ≤ w * K * S ^ m * W z)) l
    (hE.trans_le hn) (show UnitWord l by
        intro z hz
        obtain ⟨i, rfl⟩ := mem_ofFn.1 (mem_reverse.1 hz)
        exact hv i) t
  have hF : jet (u · t) l p = jet u l p t :=
    jet_clm hU hu (ContinuousMap.evalCLM ℝ t) l hp
  have hD : jet (u · t) l p = iteratedFDeriv ℝ n (u · t) p v :=
    jet_ofFn_reverse hU ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Curve a b H) (F := H)
        (ContinuousMap.evalCLM ℝ t)).comp_contDiffOn hu : ContDiffOn ℝ ∞ (u · t) U) n v hp
  rw [← hD, hF]
  simp [hE] at hB
  exact hB

end Joint

end

end NavierStokes.WeightedODEJets
