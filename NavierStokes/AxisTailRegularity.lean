module

public import NavierStokes.SlowResidualMatching
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Option.Basic
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.PropLemmas
public import Init.SimpLemmas
public import Init.Tactics
open Sum

@[expose] public section

/-!
# Regular finite tail coefficients at the symmetry axis

The radial flux is `V_n = X * beta_n`.  This module uses that identity in the
actual finite tails.  The resulting coefficient functions contain no division
by `X`; their finite indices and powers of `q` are unchanged.
-/

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NavierStokes.AxisTailRegularity
open scoped BigOperators Topology ContDiff

open SimilarityProfile (InnerPoint InnerProfile PhysicalPoint partialX Z)
open SlowExpansionResidual
open SlowResidualMatching

/-- The transport kernel after canceling the radial flux factor. -/
noncomputable def regularTransportKernel (h e α : ℝ)
    (beta u f : ℕ → InnerProfile) (w : InnerPoint) (i j : ℕ) : ℝ :=
  beta i w * (w.1 * partialX (f j) w + α * f j w) +
    u i w * Z h (e + slowOrder h j) (f j) w

/-- The radial transport kernel divided by its factor `X`. -/
noncomputable def regularRadialKernel (h : ℝ)
    (beta u : ℕ → InnerProfile) (w : InnerPoint) (i j : ℕ) : ℝ :=
  beta i w * (beta j w / 2 + w.1 * partialX (beta j) w) +
    u i w * Z h (slowOrder h j - 1) (beta j) w

/-- Same omitted pairs and final viscosity term as the original transport tail. -/
noncomputable def regularTransportTerm (N : ℕ) (h e α : ℝ)
    (beta u f : ℕ → InnerProfile) : TailIndex → InnerProfile
  | none => fun w => -Z2 h (e + slowOrder h N) (f N) w
  | some ij => fun w => regularTransportKernel h e α beta u f w ij.1 ij.2

/-- Each original radial pressure coefficient divided by `2X`, with the
factor canceled before evaluation.  In particular this defines its smooth
extension at `X = 0`, rather than using total division there. -/
noncomputable def regularPressureTerm (N : ℕ) (h C : ℝ)
    (phi u beta : ℕ → InnerProfile) : PressureIndex → InnerProfile
  | inl none => fun w => -Z2 h (slowOrder h N - 1) (beta N) w / 2
  | inl (some ij) => fun w => regularRadialKernel h beta u w ij.1 ij.2 / 2
  | inr none => fun w => AxisSourceRegularity.omegaDivX h u beta N w / 2
  | inr (some ij) => fun w => -(C⁻¹ ^ 2) * (phi ij.1 w * phi ij.2 w)

theorem tail_pair_indices {N} {ij}
    (hij : some ij ∈ transportIndices N) : ij.1 ≤ N ∧ ij.2 ≤ N := by
  have hp := ((mem_transportIndices_some N ij).1 hij).1
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hp).1),
    Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hp).2)⟩

theorem transportKernel_axisFactor h e α beta u f
    i j {w} (hX : w.1 ≠ 0) :
    transportKernel h e α (fun n => AxisSourceRegularity.axisFactor (beta n)) u f w i j =
      regularTransportKernel h e α beta u f w i j := by
  simp [transportKernel, transportPair, AxisSourceRegularity.axisFactor,
    regularTransportKernel]
  field_simp

/-- Radial transport is genuinely divisible by `X`, including at the axis. -/
theorem radialKernel_axisFactor h beta u
    i j {w} (hb : DifferentiableAt ℝ (beta j) w) :
    transportKernel h 0 (-(1 / 2))
      (fun n => AxisSourceRegularity.axisFactor (beta n)) u
      (fun n => AxisSourceRegularity.axisFactor (beta n)) w i j =
      w.1 * regularRadialKernel h beta u w i j := by
  simp only [transportKernel, transportPair, zero_add]
  rw [(show (-(1 / 2) : ℝ) * AxisSourceRegularity.axisFactor (beta j) w / w.1 =
      -(AxisSourceRegularity.axisFactor (beta j) w / (2 * w.1)) by ring), ← sub_eq_add_neg, AxisSourceRegularity.radial_advection_axisFactor hb,
    AxisSourceRegularity.Z_axisFactor h (slowOrder h j) hb]
  unfold regularRadialKernel
  ring

theorem transportTerm_axisFactor N h e α
    beta u f i {w} (hX : w.1 ≠ 0) :
    transportTerm N h e α (fun n => AxisSourceRegularity.axisFactor (beta n)) u f i w =
      regularTransportTerm N h e α beta u f i w := by
  cases i with
  | none => rfl
  | some ij => exact transportKernel_axisFactor h e α beta u f ij.1 ij.2 hX

attribute [local simp] pressureIndices

/-- All radial pressure branches have the factor `2X` before division. -/
theorem pressureTerm_axisFactor N h C
    phi u beta pressure {w}
    (hb : ∀ j ≤ N, ContDiffAt ℝ 2 (beta j) w)
    (hL : CoordinateAlgebra.L h w.2 ≠ 0)
    {i} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C (ofBeta phi u beta pressure) i w =
      2 * w.1 * regularPressureTerm N h C phi u beta i w := by
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa using hi
    cases i with
    | none =>
      change -Z2 h (0 + slowOrder h N) (AxisSourceRegularity.axisFactor (beta N)) w = _
      rw [zero_add]
      rw [show Z2 h (slowOrder h N) (AxisSourceRegularity.axisFactor (beta N)) w =
        w.1 * Z2 h (slowOrder h N - 1) (beta N) w from
          AxisSourceRegularity.Z2_axisFactor h (slowOrder h N) (hb N le_rfl) hL]
      simp [regularPressureTerm]
      ring
    | some ij =>
      change transportKernel h 0 (-(1 / 2))
        (fun n => AxisSourceRegularity.axisFactor (beta n)) u
        (fun n => AxisSourceRegularity.axisFactor (beta n)) w ij.1 ij.2 = _
      rw [radialKernel_axisFactor h beta u ij.1 ij.2 ((hb ij.2 ((tail_pair_indices hi').2)).differentiableAt (by norm_num))]
      simp [regularPressureTerm]
      ring
  | inr i =>
    cases i with
    | none =>
      change omegaCoefficient h (ofBeta phi u beta pressure) N w = _
      rw [omegaCoefficient_eq_omega]
      change AxisSourceRegularity.omega h u (fun n => AxisSourceRegularity.axisFactor (beta n)) N w = _
      rw [AxisSourceRegularity.omega_axisFactor h u beta N w hb hL]
      simp [regularPressureTerm]
      ring
    | some ij =>
      simp [pressureTerm, ofBeta, regularPressureTerm]
      ring

theorem pressureTerm_div_axisFactor N h C
    phi u beta pressure {w}
    (hb : ∀ j ≤ N, ContDiffAt ℝ 2 (beta j) w)
    (hL : CoordinateAlgebra.L h w.2 ≠ 0) (hX : w.1 ≠ 0)
    {i} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C (ofBeta phi u beta pressure) i w / (2 * w.1) =
      regularPressureTerm N h C phi u beta i w := by
  rw [pressureTerm_axisFactor N h C phi u beta pressure hb hL hi]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hX)

theorem regularTransportKernel_smoothAt h e α
    beta u f i j {w}
    (hb : ContDiffAt ℝ ∞ (beta i) w) (hu : ContDiffAt ℝ ∞ (u i) w)
    (hf : ContDiffAt ℝ ∞ (f j) w) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (regularTransportKernel h e α beta u f · i j) w := (hb.mul ((contDiffAt_fst.mul (AxisSourceRegularity.partialX_smooth hf)).add
    (contDiffAt_const.mul hf))).add
      (hu.mul (AxisSourceRegularity.Z_smooth h (e + slowOrder h j) hf hL))

theorem regularRadialKernel_smoothAt h
    beta u i j {w}
    (hbi : ContDiffAt ℝ ∞ (beta i) w) (hbj : ContDiffAt ℝ ∞ (beta j) w)
    (hu : ContDiffAt ℝ ∞ (u i) w) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (regularRadialKernel h beta u · i j) w := (hbi.mul ((hbj.div contDiffAt_const (by norm_num)).add
    (contDiffAt_fst.mul (AxisSourceRegularity.partialX_smooth hbj)))).add
      (hu.mul (AxisSourceRegularity.Z_smooth h (slowOrder h j - 1) hbj hL))

theorem regularTransportTerm_smoothOn {O} (hO : IsOpen O)
    N h e α beta u f
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hf : ∀ j ≤ N, ContDiffOn ℝ ∞ (f j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {i} (hi : i ∈ transportIndices N) :
    ContDiffOn ℝ ∞ (regularTransportTerm N h e α beta u f i) O := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  cases i with
  | none =>
    exact (AxisSourceRegularity.Z2_smooth h (e + slowOrder h N)
      ((hf N le_rfl).contDiffAt (hO.mem_nhds hw)) (hL w hw)).neg
  | some ij =>
    obtain ⟨hiN, hjN⟩ := tail_pair_indices hi
    exact regularTransportKernel_smoothAt h e α beta u f ij.1 ij.2
      ((hb ij.1 hiN).contDiffAt (hO.mem_nhds hw))
      ((hu ij.1 hiN).contDiffAt (hO.mem_nhds hw))
      ((hf ij.2 hjN).contDiffAt (hO.mem_nhds hw)) (hL w hw)

theorem regularPressureTerm_smoothOn {O} (hO : IsOpen O)
    N h C phi u beta
    (hp : ∀ j ≤ N, ContDiffOn ℝ ∞ (phi j) O)
    (hu : ∀ j ≤ N, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {i} (hi : i ∈ pressureIndices N) :
    ContDiffOn ℝ ∞ (regularPressureTerm N h C phi u beta i) O := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  have hba : ∀ j ≤ N, ContDiffAt ℝ ∞ (beta j) w :=
    fun j hj => (hb j hj).contDiffAt (hO.mem_nhds hw)
  have hua : ∀ j ≤ N, ContDiffAt ℝ ∞ (u j) w :=
    fun j hj => (hu j hj).contDiffAt (hO.mem_nhds hw)
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa using hi
    cases i with
    | none =>
      exact (AxisSourceRegularity.Z2_smooth h (slowOrder h N - 1)
        (hba N le_rfl) (hL w hw)).neg.div contDiffAt_const (by norm_num)
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices hi'
      exact (regularRadialKernel_smoothAt h beta u ij.1 ij.2 (hba ij.1 hiN)
        (hba ij.2 hjN) (hua ij.1 hiN) (hL w hw)).div contDiffAt_const (by norm_num)
  | inr i =>
    have hi' : i ∈ transportIndices N := by simpa using hi
    cases i with
    | none =>
      exact (AxisSourceRegularity.omegaDivX_smooth h u beta N w hua hba (hL w hw)).div
        contDiffAt_const (by norm_num)
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices hi'
      exact contDiffAt_const.mul (((hp ij.1 hiN).contDiffAt (hO.mem_nhds hw)).mul
        ((hp ij.2 hjN).contDiffAt (hO.mem_nhds hw)))

/-! ## Local identification with the actual coefficient functions -/

theorem transportKernel_congr_germ h e α
    {v u f v' u' f'} i j {w}
    (hv : v i =ᶠ[𝓝 w] v' i) (hu : u i =ᶠ[𝓝 w] u' i)
    (hf : f j =ᶠ[𝓝 w] f' j) :
    transportKernel h e α v u f w i j = transportKernel h e α v' u' f' w i j := by
  simp [transportKernel, transportPair, hv.eq_of_nhds, hu.eq_of_nhds,
    hf.eq_of_nhds, (partialX_congr_germ hf).eq_of_nhds,
    (Z_congr_germ h (e + slowOrder h j) hf).eq_of_nhds]

theorem transportTerm_congr_germ N h e α
    {v u f v' u' f'} {w}
    (hv : ∀ j ≤ N, v j =ᶠ[𝓝 w] v' j)
    (hu : ∀ j ≤ N, u j =ᶠ[𝓝 w] u' j)
    (hf : ∀ j ≤ N, f j =ᶠ[𝓝 w] f' j)
    {i} (hi : i ∈ transportIndices N) :
    transportTerm N h e α v u f i w = transportTerm N h e α v' u' f' i w := by
  cases i with
  | none => exact congrArg Neg.neg (Z2_congr_germ h (e + slowOrder h N) (hf N le_rfl))
  | some ij =>
    obtain ⟨hiN, hjN⟩ := tail_pair_indices hi
    exact transportKernel_congr_germ h e α ij.1 ij.2
      (hv ij.1 hiN) (hu ij.1 hiN) (hf ij.2 hjN)

theorem pressureTerm_congr_germ N h C
    {f g} {w}
    (hv : ∀ j ≤ N, f.flux j =ᶠ[𝓝 w] g.flux j)
    (hu : ∀ j ≤ N, f.axial j =ᶠ[𝓝 w] g.axial j)
    (hp : ∀ j ≤ N, f.phi j =ᶠ[𝓝 w] g.phi j)
    {i} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C f i w = pressureTerm N h C g i w := by
  cases i with
  | inl i =>
    have hi' : i ∈ transportIndices N := by simpa using hi
    exact transportTerm_congr_germ N h 0 (-(1 / 2)) hv hu hv hi'
  | inr i =>
    cases i with
    | none => exact omegaCoefficient_congr_germ h N hv hu
    | some ij =>
      obtain ⟨hiN, hjN⟩ := tail_pair_indices (by simpa using hi)
      simp [pressureTerm, (hp ij.1 hiN).eq_of_nhds, (hp ij.2 hjN).eq_of_nhds]

/-- Only agreement of the local coefficient germs is required.  Global
extensions may have different values for negative `X`. -/
theorem transportTerm_eq_regular_of_germs N h e α
    {v u f beta u' f'} {w}
    (hv : ∀ j ≤ N, v j =ᶠ[𝓝 w] AxisSourceRegularity.axisFactor (beta j))
    (hu : ∀ j ≤ N, u j =ᶠ[𝓝 w] u' j)
    (hf : ∀ j ≤ N, f j =ᶠ[𝓝 w] f' j)
    (hX : w.1 ≠ 0) {i} (hi : i ∈ transportIndices N) :
    transportTerm N h e α v u f i w = regularTransportTerm N h e α beta u' f' i w := by
  rw [transportTerm_congr_germ N h e α hv hu hf hi]
  exact transportTerm_axisFactor N h e α beta u' f' i hX

theorem pressureTerm_eq_regular_of_germs N h C
    {f} {phi u beta} {w}
    (hv : ∀ j ≤ N, f.flux j =ᶠ[𝓝 w] AxisSourceRegularity.axisFactor (beta j))
    (hu : ∀ j ≤ N, f.axial j =ᶠ[𝓝 w] u j)
    (hp : ∀ j ≤ N, f.phi j =ᶠ[𝓝 w] phi j)
    (hb : ∀ j ≤ N, ContDiffAt ℝ 2 (beta j) w)
    (hL : CoordinateAlgebra.L h w.2 ≠ 0) (hX : w.1 ≠ 0)
    {i} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C f i w / (2 * w.1) = regularPressureTerm N h C phi u beta i w := by
  rw [(pressureTerm_congr_germ N h C hv hu hp hi : pressureTerm N h C f i w =
      pressureTerm N h C (ofBeta phi u beta f.pressure) i w)]
  exact pressureTerm_div_axisFactor N h C phi u beta f.pressure hb hL hX hi

/-- Equality on the nonnegative part of an open set gives the needed germ
at every positive radial coordinate.  No negative-coordinate matching is used. -/
theorem germ_of_nonnegative_eqOn {O} (hO : IsOpen O)
    {f g : InnerProfile} (hfg : ∀ w ∈ O, 0 ≤ w.1 → f w = g w)
    {w} (hw : w ∈ O) (hX : 0 < w.1) : f =ᶠ[𝓝 w] g := by
  filter_upwards [hO.mem_nhds hw, ((isOpen_lt continuous_const continuous_fst).mem_nhds hX : ∀ᶠ y in 𝓝 w, 0 < y.1)] with y hy hyX
  exact hfg y hy hyX.le

theorem transportTerm_eq_regular_on_nonnegative {O} (hO : IsOpen O)
    N h e α {v u f beta u' f'}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → v j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → u j w = u' j w)
    (hf : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f j w = f' j w)
    {w} (hw : w ∈ O) (hX : 0 < w.1)
    {i} (hi : i ∈ transportIndices N) :
    transportTerm N h e α v u f i w = regularTransportTerm N h e α beta u' f' i w := transportTerm_eq_regular_of_germs N h e α
    (fun j hj => germ_of_nonnegative_eqOn hO (hv j hj) hw hX)
    (fun j hj => germ_of_nonnegative_eqOn hO (hu j hj) hw hX)
    (fun j hj => germ_of_nonnegative_eqOn hO (hf j hj) hw hX) hX.ne' hi

theorem pressureTerm_eq_regular_on_nonnegative {O} (hO : IsOpen O)
    N h C {f} {phi u beta}
    (hv : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.flux j w = w.1 * beta j w)
    (hu : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.axial j w = u j w)
    (hp : ∀ j ≤ N, ∀ w ∈ O, 0 ≤ w.1 → f.phi j w = phi j w)
    (hb : ∀ j ≤ N, ContDiffOn ℝ ∞ (beta j) O)
    (hL : ∀ w ∈ O, CoordinateAlgebra.L h w.2 ≠ 0)
    {w} (hw : w ∈ O) (hX : 0 < w.1)
    {i} (hi : i ∈ pressureIndices N) :
    pressureTerm N h C f i w / (2 * w.1) = regularPressureTerm N h C phi u beta i w := pressureTerm_eq_regular_of_germs N h C
    (fun j hj => germ_of_nonnegative_eqOn hO (hv j hj) hw hX)
    (fun j hj => germ_of_nonnegative_eqOn hO (hu j hj) hw hX)
    (fun j hj => germ_of_nonnegative_eqOn hO (hp j hj) hw hX)
    (fun j hj => ((hb j hj).contDiffAt (hO.mem_nhds hw)).of_le
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl 2).le)
    (hL w hw) hX.ne' hi

/-! ## The same finite monomials, with regular inner coefficients -/

theorem angular_power_lower {h} (hh : 0 ≤ h) N
    {i} (hi : i ∈ transportIndices N) :
    2 * (N : ℝ) * h - 2 ≤ transportPower N h (angularExponent h) i := by
  have hb := common_tail_power_lower hh N
  exact hb.1 ▸ hb.2.1.trans (transportPower_lower hh N (angularExponent h) hi)

theorem axial_power_lower {h} (hh : 0 ≤ h) N
    {i} (hi : i ∈ transportIndices N) :
    2 * (N : ℝ) * h - 2 ≤ transportPower N h (axialExponent h) i := by
  have hb := common_tail_power_lower hh N
  exact hb.1 ▸ hb.2.2.trans (transportPower_lower hh N (axialExponent h) hi)

theorem radial_power_lower {h} (hh : 0 ≤ h) N
    {i} (hi : i ∈ pressureIndices N) :
    2 * (N : ℝ) * h - 2 ≤ pressurePower N h i - 1 := by
  have hb := (common_tail_power_lower hh N).1
  have hp := pressurePower_lower hh N hi
  linarith

/-! ## Actual smoothness through `X = 0` and even radial pullbacks -/

end NavierStokes.AxisTailRegularity
