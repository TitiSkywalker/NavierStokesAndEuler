module

public import NavierStokes.ResidualStability
public import NavierStokes.DiagonalJetBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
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
public import Init.Tactics
public import Lean.Meta.Tactic.NormCast
open Real

@[expose] public section

/-!
# Residual flatness from quantitative finite-stage data

The finite approximation used in the proof depends on the requested jet order
and decay power. Stage constants and neighborhoods may depend on that stage;
the loss of powers in the background estimates must not. All jet estimates
refer to actual iterated Fréchet derivatives of the displayed fields.
-/

noncomputable section

namespace NavierStokes.DiagonalResidual

open Set Filter Function
open scoped Topology BigOperators ContDiff

local instance : NormedAddCommGroup
    (ProblemStatement.SpaceTime →L[ℝ] ProblemStatement.SpaceTime →L[ℝ] ProblemStatement.Space) :=
  inferInstance
local instance : NormedSpace ℝ
    (ProblemStatement.SpaceTime →L[ℝ] ProblemStatement.SpaceTime →L[ℝ] ProblemStatement.Space) :=
  inferInstance

section Rates

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A single quantitative order for one actual derivative. -/
def JetRate (l : Filter D) (q : D → ℝ) (f : D → V) (m : ℕ) (r : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ x in l, ‖iteratedFDeriv ℝ m f x‖ ≤ C * (q x) ^ r

/-- A common constant and neighborhood for a finite list of actual jets. -/
def FiniteJetRate (l : Filter D) (q : D → ℝ) (f : D → V) (M : ℕ) (r : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ x in l, ∀ m ≤ M,
    ‖iteratedFDeriv ℝ m f x‖ ≤ C * (q x) ^ r

theorem JetRate.weaken {l} {q} {f : D → V} {m} {r s}
    (hf : JetRate l q f m r) (hq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1) (hsr : s ≤ r) :
    JetRate l q f m s := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hq, hb] with x hx hA
  exact hA.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hx.1 hx.2 hsr) hC)

theorem finiteJetRate_of_jetRate {l} {q} {f : D → V} {r}
    (hq : ∀ᶠ x in l, 0 < q x) M :
    (∀ m ≤ M, JetRate l q f m r) → FiniteJetRate l q f M r := by
  induction M with
  | zero =>
      intro h
      obtain ⟨C, hC, hb⟩ := h 0 le_rfl
      refine ⟨C, hC, ?_⟩
      filter_upwards [hb] with x hx
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      exact hx
  | succ M ih =>
      intro h
      obtain ⟨A, hA, ha⟩ := ih (fun m hm => h m (by omega))
      obtain ⟨B, hB, hb⟩ := h (M + 1) le_rfl
      refine ⟨A + B, add_nonneg hA hB, ?_⟩
      filter_upwards [hq, ha, hb] with x hx hax hbx
      intro m hm
      by_cases hmM : m ≤ M
      · exact (hax m hmM).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hB) (rpow_nonneg hx.le r))
      · have hm' : m = M + 1 := by omega
        subst m
        exact hbx.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hA) (rpow_nonneg hx.le r))

theorem JetRate.add {l} {q} {f g : D → V} {m} {r}
    {U} (hf : JetRate l q f m r) (hg : JetRate l q g m r)
    (hU : IsOpen U) (hlU : ∀ᶠ x in l, x ∈ U)
    (hsf : ContDiffOn ℝ ∞ f U) (hsg : ContDiffOn ℝ ∞ g U) :
    JetRate l q (fun x => f x + g x) m r := by
  obtain ⟨A, hA, ha⟩ := hf
  obtain ⟨B, hB, hb⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [hlU, ha, hb] with x hx hax hbx
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ :=
      ResidualStability.norm_jet_add_le hU hsf hsg hx m
    _ ≤ A * (q x) ^ r + B * (q x) ^ r := add_le_add hax hbx
    _ = (A + B) * (q x) ^ r := (add_mul _ _ _).symm

theorem JetRate.congr_on {l} {q} {f g : D → V} {m} {r}
    {U} (hf : JetRate l q f m r) (hU : IsOpen U)
    (hlU : ∀ᶠ x in l, x ∈ U) (hfg : EqOn f g U) : JetRate l q g m r := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlU, hb] with x hx hA
  rwa [← ResidualStability.iteratedFDeriv_eqOn hU hfg m hx]

end Rates

section Powers

/-- A nonnegative upper bound for every loss in a finite derivative list. -/
def maxJetLoss (L : ℕ → ℝ) (M : ℕ) : ℝ :=
  max 0 ((Finset.range (M + 1)).sup'
    ⟨0, Finset.mem_range.2 (Nat.succ_pos M)⟩ L)

theorem le_maxJetLoss L {m M} (hm : m ≤ M) : L m ≤ maxJetLoss L M := (Finset.le_sup' L (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans (le_max_right _ _)

theorem power_product_le {q A B r s n : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : n ≤ r + s) :
    (A * q ^ r) * (B * q ^ s) ≤ (A * B) * q ^ n := by
  calc
    _ = (A * B) * q ^ (r + s) := by rw [rpow_add hq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hq hq1 hn) (mul_nonneg hA hB)

end Powers


section Residual

open ProblemStatement ResidualStability

/-- Quantitative residual stability packaged as an eventual power estimate.
The background exponent `b` is paid for by selecting tail order `n+b`. -/
theorem residualDifference_jetRate {U} {l}
    {q} {u w : VelocityField} {p r : PressureField}
    (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U)
    (hq : ∀ᶠ z in l, 0 < q z ∧ q z ≤ 1)
    (hu : ContDiffOn ℝ ∞ u U) (hw : ContDiffOn ℝ ∞ w U)
    (hp : ContDiffOn ℝ ∞ p U) (hr : ContDiffOn ℝ ∞ r U)
    m {b n} (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hbg : FiniteJetRate l q u (m + 1) (-b))
    (hwu : FiniteJetRate l q w (m + 2) (n + b))
    (hpr : FiniteJetRate l q r (m + 1) (n + b)) :
    JetRate l q (residualDifference u w p r) m n := by
  obtain ⟨A, hA, hAb⟩ := hbg
  obtain ⟨W, hW, hWb⟩ := hwu
  obtain ⟨P, hP, hPb⟩ := hpr
  let K : ℝ := ‖spaceRestriction Space‖ * (2 : ℝ) ^ m
  let C : ℝ := ‖timeJet‖ * W + ‖laplaceJet‖ * W + ‖pressureJet‖ * P +
    K * A * W + K * W * A + K * W * W
  refine ⟨C, ?_, ?_⟩
  · dsimp [C, K]
    positivity
  · filter_upwards [hlU, hq, hAb, hWb, hPb] with z hz hqz hAz hWz hPz
    exact (residualDifference_jet_bound hU hu hw hp hr hz m hAz hWz hPz).trans ((fun {q A W P b n t d p k : ℝ}
        (hq : 0 < q) (hq1 : q ≤ 1) (hA : 0 ≤ A) (hW : 0 ≤ W) (hP : 0 ≤ P)
        (hb : 0 ≤ b) (hn : 0 ≤ n)
        (ht : 0 ≤ t) (hd : 0 ≤ d) (hp : 0 ≤ p) (hk : 0 ≤ k) ↦ show t * (W * q ^ (n + b)) + d * (W * q ^ (n + b)) + p * (P * q ^ (n + b)) +
          k * (A * q ^ (-b)) * (W * q ^ (n + b)) +
          k * (W * q ^ (n + b)) * (A * q ^ (-b)) +
          k * (W * q ^ (n + b)) * (W * q ^ (n + b)) ≤
          (t * W + d * W + p * P + k * A * W + k * W * A + k * W * W) * q ^ n by
          have hC : q ^ (n + b) ≤ q ^ n :=
            rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
          have hB := mul_le_mul_of_nonneg_left hC hW
          calc
            _ ≤ t * (W * q ^ n) + d * (W * q ^ n) + p * (P * q ^ n) +
                k * ((A * W) * q ^ n) + k * ((W * A) * q ^ n) + k * ((W * W) * q ^ n) := by
              simpa [mul_assoc] using add_le_add (add_le_add (add_le_add (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left hB ht) (mul_le_mul_of_nonneg_left hB hd)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hP) hp)) (mul_le_mul_of_nonneg_left (power_product_le hq hq1 hA hW (show n ≤ -b + (n + b) by linarith)) hk)) (mul_le_mul_of_nonneg_left (power_product_le hq hq1 hW hA (show n ≤ (n + b) + -b by linarith)) hk)) (mul_le_mul_of_nonneg_left (power_product_le hq hq1 hW hW (show n ≤ (n + b) + (n + b) by linarith)) hk)
            _ = _ := by ring) hqz.1 hqz.2 hA hW hP hb hn
        (norm_nonneg timeJet) (norm_nonneg laplaceJet) (norm_nonneg pressureJet)
        (show 0 ≤ K by dsimp [K]; positivity))

/-- For each requested order choose a single sufficiently advanced stage.
Only the jets through `m+2` of its tail are used, and the background power
losses are independent of the stage. Constants and neighborhoods may depend
on the stage and derivative order. -/
theorem residual_jetRate_of_stages {U} {l}
    {q} {u : VelocityField} {p : PressureField}
    {uStage : ℕ → VelocityField} {pStage : ℕ → PressureField}
    {g Lbg Ltail Lres : ℕ → ℝ}
    (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U)
    (hq : ∀ᶠ z in l, 0 < q z ∧ q z ≤ 1)
    (hu : ContDiffOn ℝ ∞ u U) (hp : ContDiffOn ℝ ∞ p U)
    (hus : ∀ J, ContDiffOn ℝ ∞ (uStage J) U)
    (hps : ∀ J, ContDiffOn ℝ ∞ (pStage J) U)
    (hg : Tendsto g atTop atTop)
    (hbg : ∀ J m, JetRate l q (uStage J) m (-Lbg m))
    (htu : ∀ J m, m ≤ J →
      JetRate l q (fun z => u z - uStage J z) m (g J - Ltail m))
    (htp : ∀ J m, m ≤ J →
      JetRate l q (fun z => p z - pStage J z) m (g J - Ltail m))
    (hres : ∀ J m, JetRate l q
      (fun z => navierStokesResidual (uStage J) (pStage J) z.1 z.2) m (g J - Lres m))
    m n (hn : 0 ≤ n) :
    JetRate l q (fun z => navierStokesResidual u p z.1 z.2) m n := by
  let b := maxJetLoss Lbg (m + 1)
  let t := maxJetLoss Ltail (m + 2)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    (hg.eventually (eventually_ge_atTop (max (n + b + t) (n + Lres m))))
  let J := max (m + 2) J₀
  have hgJ : max (n + b + t) (n + Lres m) ≤ g J := hJ₀ J (le_max_right _ _)
  have hF : n + b + t ≤ g J := (le_max_left _ _).trans hgJ
  have hD : n + Lres m ≤ g J := (le_max_right _ _).trans hgJ
  have hC : ∀ᶠ z in l, 0 < q z := hq.mono (fun _ hz => hz.1)
  have hA (k : ℕ) (hk : k ≤ m + 2) : n + b ≤ g J - Ltail k := by grind [le_maxJetLoss]
  have hB := ResidualRegularity.contDiffOn_residual hU (hus J) (hps J)
  have hE := ((hres J m).weaken hq (by linarith) : JetRate l q
      (fun z => navierStokesResidual (uStage J) (pStage J) z.1 z.2) m n).add (residualDifference_jetRate hU hlU hq (hus J) (hu.sub (hus J))
          (hps J) (hp.sub (hps J)) m ((fun L M ↦ (le_max_left _ _ : 0 ≤ maxJetLoss L M)) Lbg (m + 1) : 0 ≤ b) hn (show FiniteJetRate l q (uStage J) (m + 1) (-b) by
              apply finiteJetRate_of_jetRate hC
              intro k hk
              exact (hbg J k).weaken hq (neg_le_neg (le_maxJetLoss Lbg hk))) (show FiniteJetRate l q (fun z => u z - uStage J z) (m + 2) (n + b) by
              apply finiteJetRate_of_jetRate hC
              intro k hk
              exact (htu J k (hk.trans (le_max_left _ _ : m + 2 ≤ J))).weaken hq (hA k hk)) (show FiniteJetRate l q (fun z => p z - pStage J z) (m + 1) (n + b) by
              apply finiteJetRate_of_jetRate hC
              intro k hk
              exact (htp J k (by omega)).weaken hq (hA k (by omega)))) hU hlU hB ((ResidualRegularity.contDiffOn_residual hU ((hus J).add (hu.sub (hus J)))
      ((hps J).add (hp.sub (hps J)))).sub hB : ContDiffOn ℝ ∞
      (residualDifference (uStage J) (fun z => u z - uStage J z)
        (pStage J) (fun z => p z - pStage J z)) U)
  rwa [(show (fun z => navierStokesResidual (uStage J) (pStage J) z.1 z.2 +
        residualDifference (uStage J) (fun y => u y - uStage J y)
          (pStage J) (fun y => p y - pStage J y) z) =
      (fun z => navierStokesResidual u p z.1 z.2) by
      funext z
      simp only [residualDifference, (show (fun z => uStage J z + (u z - uStage J z)) = u by
          funext z
          abel), (show (fun z => pStage J z + (p z - pStage J z)) = p by
          funext z
          abel)]
      abel)] at hE

end Residual

section DiagonalBridge

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual diagonal tail provides the `JetRate` used in the residual
theorem. This is a fixed-prefix rate, not all-order flatness of that tail. -/
theorem jetRate_diagonal_tail {a} (ha : Tendsto a atTop atTop)
    {q} {A : ℕ → D → V} {g L} {U} {l}
    (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hg : Monotone g)
    (hb : DiagonalJetBounds.CutStageBounds a q A g L U)
    (hlU : ∀ᶠ x in l, x ∈ U) (hlq : ∀ᶠ x in l, 0 < q x ∧ q x ≤ 1)
    (hqzero : Tendsto q l (𝓝 0)) J m (hm : m ≤ J + 3) :
    JetRate l q
      (fun x => SolenoidalDiagonal.potentialSum a q A x -
        DiagonalJetBounds.uncutPrefix A (J + 1) x) m (g (J + 1) - L m) := by
  obtain ⟨δ, hδ, hB⟩ :=
    DiagonalJetBounds.partialPotential_eventuallyEq_uncut a q A (J + 1)
  refine ⟨(1 / 2 : ℝ) ^ J, by positivity, ?_⟩
  filter_upwards [hlU, hlq, hqzero.eventually (gt_mem_nhds hδ)] with x hx hqx hC
  rw [← (SolenoidalDiagonal.iteratedFDeriv_eventuallyEq (show (fun y => SolenoidalDiagonal.potentialSum a q A y -
        SolenoidalDiagonal.partialPotential a q A (J + 1) y) =ᶠ[𝓝 x]
      (fun y => SolenoidalDiagonal.potentialSum a q A y -
        DiagonalJetBounds.uncutPrefix A (J + 1) y) by
      filter_upwards [(hB x (hq.contDiffAt (hU.mem_nhds hx)).continuousAt
          (by simpa [abs_of_pos hqx.1] using hC))] with y hy
      rw [hy]) m).self_of_nhds]
  exact DiagonalJetBounds.potential_tail_jet_bound ha hU hq hA hg hb hx
    hqx.1 hqx.2 J m hm

end DiagonalBridge

section DiagonalVelocity

open ProblemStatement ResidualStability

/-- A spatial curl costs one actual full derivative and a fixed operator
norm, independently of the chosen diagonal prefix. -/
theorem JetRate.spatialCurl {U} {l}
    {q} {A : VelocityField} {m} {r}
    (hbound : JetRate l q A (m + 1) r) (hU : IsOpen U)
    (hlU : ∀ᶠ z in l, z ∈ U) (hA : ContDiffOn ℝ ∞ A U) :
    JetRate l q (SpatialCurl.spatialCurl A) m r := by
  obtain ⟨C, hC, hb⟩ := hbound
  let K : ℝ := ‖SpatialCurl.curlLinear.comp (spaceRestriction Space)‖
  refine ⟨K * C, mul_nonneg
    (norm_nonneg (SpatialCurl.curlLinear.comp (spaceRestriction Space))) hC, ?_⟩
  filter_upwards [hlU, hb] with z hz hB
  calc
    _ ≤ K * ‖iteratedFDeriv ℝ (m + 1) A z‖ :=
      norm_iteratedFDeriv_spatialCurl_le hU hA hz m
    _ ≤ K * (C * (q z) ^ r) := mul_le_mul_of_nonneg_left hB
      (norm_nonneg (SpatialCurl.curlLinear.comp (spaceRestriction Space)))
    _ = (K * C) * (q z) ^ r := (mul_assoc _ _ _).symm

theorem spatialCurl_sub_on {U} {A B : VelocityField}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    EqOn (SpatialCurl.spatialCurl (fun z => A z - B z))
      (fun z => SpatialCurl.spatialCurl A z - SpatialCurl.spatialCurl B z) U := by
  intro z hz
  change SpatialCurl.curlLinear
      (fderiv ℝ (fun y => A (z.1, y) - B (z.1, y)) z.2) = _
  simp only [fderiv_fun_sub (spatialSlice_differentiable hU hA hz) (spatialSlice_differentiable hU hB hz), map_sub]
  rfl

/-- The velocity tail of the actual solenoidal diagonal construction has a
fixed-prefix jet rate, obtained from one higher potential derivative. -/
theorem jetRate_diagonal_velocity_tail {a} (ha : Tendsto a atTop atTop)
    {q} {A : ℕ → VelocityField} {g L}
    {U} {l}
    (hU : IsOpen U) (hqpos : ∀ z ∈ U, 0 < q z) (hq : ContDiffOn ℝ ∞ q U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hg : Monotone g)
    (hb : DiagonalJetBounds.CutStageBounds a q A g L U)
    (hlU : ∀ᶠ z in l, z ∈ U) (hlq : ∀ᶠ z in l, 0 < q z ∧ q z ≤ 1)
    (hqzero : Tendsto q l (𝓝 0)) J m (hm : m + 1 ≤ J + 3) :
    JetRate l q
      (fun z => SolenoidalDiagonal.velocitySum a q A z -
        SpatialCurl.spatialCurl (DiagonalJetBounds.uncutPrefix A (J + 1)) z)
      m (g (J + 1) - L (m + 1)) := by
  have hC := SolenoidalDiagonal.potentialSum_contDiffOn ha hU hqpos hq hA
  have hB : ContDiffOn ℝ ∞ (DiagonalJetBounds.uncutPrefix A (J + 1)) U :=
    ContDiffOn.sum (fun j _ => hA j)
  exact ((jetRate_diagonal_tail ha hU hq hA hg hb hlU hlq hqzero J (m + 1) hm).spatialCurl hU hlU (hC.sub hB)).congr_on hU hlU
    (spatialCurl_sub_on hU hC hB)

end DiagonalVelocity

end NavierStokes.DiagonalResidual
