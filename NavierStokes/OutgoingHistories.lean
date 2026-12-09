module

public import NavierStokes.ProfileHistories
public import NavierStokes.CorrectedPulseAmplitude
public import NavierStokes.SchedulePressure
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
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
public import Init.Notation
public import Init.NotationExtra
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Real

@[expose] public section

/-!
# Actual histories of the corrected outgoing fields

The first coordinate is the global logarithmic radius `y`, with normalized
`X = exp y`.  In particular smoothness here is not smoothness at the radial
axis.  Every history starts with the integral of the explicit ideal past and
then integrates the same corrected angular field and the same axial field.
The axial amplitude can be any smooth function of the parameter.

`I` and `J` omit the common physical factor `sqrt 2`.  For arbitrary entrance
radius `XR`, the physical factors are `XR` for `M,S` and `XR * sqrt (2*XR)`
for `I,J`.  These factors cancel from both normalized lags.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingSchedule NavierStokes.OutgoingTail
open NavierStokes.AngularMomentReset NavierStokes.UniformAngularReset
open NavierStokes.StressAlgebra

namespace NavierStokes.OutgoingHistories
open scoped Topology ContDiff

abbrev Point := ℝ × ℝ
abbrev Field := Point → ℝ
noncomputable abbrev dY := ProfileHistories.radialPartial
noncomputable abbrev dEta := ProfileHistories.parameterPartial

/-- The whole log-coordinate plane; this is not a radial domain at `X=0`. -/
noncomputable def logDomain : ProfileHistories.RadialDomain where
  carrier := univ
  isOpen := isOpen_univ
  scale_mem := by intros; trivial

theorem dY_hasDerivAt {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun y => f (y, p.2)) (dY f p) p.1 :=
  ProfileHistories.radialPartial_hasDerivAt logDomain hf.contDiffOn (mem_univ p)

theorem dEta_hasDerivAt {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun eta => f (p.1, eta)) (dEta f p) p.2 :=
  ProfileHistories.parameterPartial_hasDerivAt logDomain hf.contDiffOn (mem_univ p)

theorem dY_eq_deriv {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    dY f p = deriv (fun y => f (y, p.2)) p.1 := (dY_hasDerivAt hf p).deriv.symm

theorem dEta_eq_deriv {f : Field} (hf : ContDiff ℝ ∞ f) (p : Point) :
    dEta f p = deriv (fun eta => f (p.1, eta)) p.2 := (dEta_hasDerivAt hf p).deriv.symm

theorem dY_smooth {f : Field} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dY f) := contDiffOn_univ.1 (ProfileHistories.radialPartial_smooth logDomain hf.contDiffOn)

theorem dEta_smooth {f : Field} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dEta f) := contDiffOn_univ.1 (ProfileHistories.parameterPartial_smooth logDomain hf.contDiffOn)

/-- A fixed incoming integral plus a finite log-coordinate integral. -/
noncomputable def history (initial : ℝ → ℝ) (f : Field) (p : Point) : ℝ :=
  initial p.2 + ProfileHistories.primitive f p

theorem prefix_smooth {initial} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (history initial f) := (hi.comp contDiff_snd).add
    (contDiffOn_univ.1 (ProfileHistories.primitive_smooth logDomain hf.contDiffOn))

theorem prefix_hasDerivAt {initial} {f : Field}
    (hf : ContDiff ℝ ∞ f) p :
    HasDerivAt (fun y => history initial f (y, p.2)) (f p) p.1 := by
  unfold history
  exact
    (ProfileHistories.primitive_hasDerivAt logDomain hf.contDiffOn (mem_univ p)).const_add
      (initial p.2)

theorem dEta_prefix {initial} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) (p : Point) :
    dEta (history initial f) p = deriv initial p.2 + ProfileHistories.primitive (dEta f) p := by
  have he := (dEta_hasDerivAt (prefix_smooth hi hf) p).unique (((hi.differentiable (by simp) p.2).hasDerivAt).add
      (ProfileHistories.parameterPartial_hasDerivAt logDomain
        (ProfileHistories.primitive_smooth logDomain hf.contDiffOn) (mem_univ p)))
  rw [ProfileHistories.parameterPartial_primitive logDomain hf.contDiffOn (mem_univ p)] at he
  exact he

theorem dEta_prefix_hasDerivAt {initial} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) (p : Point) :
    HasDerivAt (fun y => dEta (history initial f) (y, p.2)) (dEta f p) p.1 := by
  convert! ((ProfileHistories.primitive_hasDerivAt logDomain
      (dEta_smooth hf).contDiffOn (mem_univ p)).const_add (deriv initial p.2)) using 1
  funext y
  exact dEta_prefix hi hf (y, p.2)

theorem dEta_mul {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Point) :
    dEta (fun q => f q * g q) p = dEta f p * g p + f p * dEta g p :=
  (dEta_hasDerivAt (hf.mul hg) p).unique ((dEta_hasDerivAt hf p).mul (dEta_hasDerivAt hg p))

noncomputable def X (p : Point) : ℝ := exp p.1

theorem X_pos p : 0 < X p := exp_pos _
theorem X_smooth : ContDiff ℝ ∞ X := contDiff_fst.exp
theorem X_hasDerivAt p : HasDerivAt (fun y => X (y, p.2)) (X p) p.1 :=
  Real.hasDerivAt_exp p.1
theorem dEta_X (p : Point) : dEta X p = 0 :=
  (dEta_hasDerivAt X_smooth p).unique (hasDerivAt_const p.2 (exp p.1))

variable {d : TailData} {K : ℝ}

noncomputable def E (w : ResetWitness d K) : Field := correctedAngular d w.coefficients
noncomputable def U (d : TailData) (Amp : ℝ → ℝ) : Field := axial d.core Amp
noncomputable def H (w : ResetWitness d K) (p : Point) : ℝ := exp (p.1 / 2) * E w p

noncomputable def massWeight (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := X p * U d Amp p
noncomputable def angularWeight (w : ResetWitness d K) (p : Point) : ℝ := X p * H w p
noncomputable def transportWeight (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p * (U d Amp p * H w p)
noncomputable def energyDensity (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  U d Amp p ^ 2 - E w p ^ 2 / 2
noncomputable def energyWeight (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p * energyDensity w Amp p
noncomputable def pressureWeight (w : ResetWitness d K) (p : Point) : ℝ := E w p ^ 2 / 2

noncomputable def initialM (eta : ℝ) : ℝ := 4 * eta
noncomputable def initialI (d : TailData) (eta : ℝ) : ℝ := (5 / 8) * d.core.P * shape eta
noncomputable def initialJ (d : TailData) (eta : ℝ) : ℝ := (5 / 2) * d.core.P * eta * shape eta
noncomputable def initialS (d : TailData) (eta : ℝ) : ℝ :=
  16 * eta ^ 2 - (5 / 12) * d.core.P ^ 2 * shape eta ^ 2
noncomputable def initialPi (d : TailData) (eta : ℝ) : ℝ :=
  SchedulePressure.axisPressure d eta + (5 / 2) * d.core.P ^ 2 * shape eta ^ 2

noncomputable def M (d : TailData) (Amp : ℝ → ℝ) : Field := history initialM (massWeight d Amp)
noncomputable def I (w : ResetWitness d K) : Field := history (initialI d) (angularWeight w)
noncomputable def J (w : ResetWitness d K) (Amp : ℝ → ℝ) : Field := history (initialJ d) (transportWeight w Amp)
noncomputable def S (w : ResetWitness d K) (Amp : ℝ → ℝ) : Field := history (initialS d) (energyWeight w Amp)
noncomputable def Pi (w : ResetWitness d K) : Field := history (initialPi d) (pressureWeight w)

theorem E_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (E w) :=
  correctedAngular_contDiff d w.coefficients w.smooth
theorem E_pos (w : ResetWitness d K) p : 0 < E w p := w.positive p
theorem U_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (U d Amp) := axial_contDiff d.core ha
theorem H_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (H w) :=
  (contDiff_fst.div_const 2).exp.mul (E_smooth w)
theorem H_pos (w : ResetWitness d K) p : 0 < H w p :=
  mul_pos (exp_pos _) (E_pos w p)

theorem angularWeight_eq (w : ResetWitness d K) p :
    angularWeight w p = exp (3 * p.1 / 2) * E w p := by
  simp only [angularWeight, X, H, ← mul_assoc, ← exp_add]
  congr 2
  ring

theorem massWeight_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (massWeight d Amp) := X_smooth.mul (U_smooth d ha)
theorem angularWeight_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (angularWeight w) :=
  X_smooth.mul (H_smooth w)
theorem transportWeight_smooth (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (transportWeight w Amp) :=
  X_smooth.mul ((U_smooth d ha).mul (H_smooth w))
theorem energyDensity_smooth (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (energyDensity w Amp) :=
  ((U_smooth d ha).pow 2).sub (((E_smooth w).pow 2).div_const 2)
theorem energyWeight_smooth (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (energyWeight w Amp) :=
  X_smooth.mul (energyDensity_smooth w ha)
theorem pressureWeight_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (pressureWeight w) :=
  ((E_smooth w).pow 2).div_const 2

theorem initialM_smooth : ContDiff ℝ ∞ initialM := contDiff_const.mul contDiff_id
theorem initialI_smooth d : ContDiff ℝ ∞ (initialI d) := contDiff_const.mul shape_contDiff
theorem initialJ_smooth d : ContDiff ℝ ∞ (initialJ d) :=
  (contDiff_const.mul contDiff_id).mul shape_contDiff
theorem initialS_smooth d : ContDiff ℝ ∞ (initialS d) :=
  (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (shape_contDiff.pow 2))
theorem initialPi_smooth d : ContDiff ℝ ∞ (initialPi d) :=
  (SchedulePressure.axisPressure_contDiff d).add (contDiff_const.mul (shape_contDiff.pow 2))

theorem M_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (M d Amp) := prefix_smooth initialM_smooth (massWeight_smooth d ha)
theorem I_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (I w) :=
  prefix_smooth (initialI_smooth d) (angularWeight_smooth w)
theorem J_smooth (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (J w Amp) := prefix_smooth (initialJ_smooth d) (transportWeight_smooth w ha)
theorem S_smooth (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (S w Amp) := prefix_smooth (initialS_smooth d) (energyWeight_smooth w ha)
theorem Pi_smooth (w : ResetWitness d K) : ContDiff ℝ ∞ (Pi w) :=
  prefix_smooth (initialPi_smooth d) (pressureWeight_smooth w)

theorem M_hasDerivAt d {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => M d Amp (y, p.2)) (X p * U d Amp p) p.1 :=
  prefix_hasDerivAt (massWeight_smooth d ha) p
theorem I_hasDerivAt (w : ResetWitness d K) p :
    HasDerivAt (fun y => I w (y, p.2)) (X p * H w p) p.1 :=
  prefix_hasDerivAt (angularWeight_smooth w) p
theorem J_hasDerivAt (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => J w Amp (y, p.2)) (X p * (U d Amp p * H w p)) p.1 :=
  prefix_hasDerivAt (transportWeight_smooth w ha) p
theorem S_hasDerivAt (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => S w Amp (y, p.2)) (X p * energyDensity w Amp p) p.1 :=
  prefix_hasDerivAt (energyWeight_smooth w ha) p
theorem Pi_hasDerivAt (w : ResetWitness d K) p :
    HasDerivAt (fun y => Pi w (y, p.2)) (E w p ^ 2 / 2) p.1 :=
  prefix_hasDerivAt (pressureWeight_smooth w) p

theorem dEta_M_hasDerivAt d {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => dEta (M d Amp) (y, p.2)) (X p * dEta (U d Amp) p) p.1 := by
  have hd := dEta_prefix_hasDerivAt initialM_smooth (massWeight_smooth d ha) p
  simp [(fun d {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) p ↦ show dEta (massWeight d Amp) p = X p * dEta (U d Amp) p by
      unfold massWeight
      rw [dEta_mul X_smooth (U_smooth d ha), dEta_X, zero_mul, zero_add]) d ha] at hd
  exact hd

theorem dEta_J_hasDerivAt (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => dEta (J w Amp) (y, p.2))
      (X p * (dEta (U d Amp) p * H w p + U d Amp p * dEta (H w) p)) p.1 := by
  have hd := dEta_prefix_hasDerivAt (initialJ_smooth d) (transportWeight_smooth w ha) p
  simp [(fun w {Amp : ℝ → ℝ}
      (ha : ContDiff ℝ ∞ Amp) p ↦ show dEta (transportWeight w Amp) p =
        X p * (dEta (U d Amp) p * H w p + U d Amp p * dEta (H w) p) by
      unfold transportWeight
      rw [dEta_mul X_smooth ((U_smooth d ha).mul (H_smooth w)),
        dEta_X, zero_mul, zero_add, dEta_mul (U_smooth d ha) (H_smooth w)]) w ha] at hd
  exact hd

theorem dEta_S_hasDerivAt (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => dEta (S w Amp) (y, p.2))
      (X p * (2 * U d Amp p * dEta (U d Amp) p - E w p * dEta (E w) p)) p.1 := by
  have hd := dEta_prefix_hasDerivAt (initialS_smooth d) (energyWeight_smooth w ha) p
  simp [(fun w {Amp : ℝ → ℝ}
      (ha : ContDiff ℝ ∞ Amp) p ↦ show dEta (energyWeight w Amp) p = X p *
        (2 * U d Amp p * dEta (U d Amp) p - E w p * dEta (E w) p) by
      unfold energyWeight
      rw [dEta_mul X_smooth (energyDensity_smooth w ha),
        dEta_X, zero_mul, zero_add, (fun w {Amp : ℝ → ℝ}
          (ha : ContDiff ℝ ∞ Amp) p ↦ show dEta (energyDensity w Amp) p =
            2 * U d Amp p * dEta (U d Amp) p - E w p * dEta (E w) p by
            simpa [Nat.cast_ofNat, pow_one, Nat.reduceSub] using ((dEta_hasDerivAt (energyDensity_smooth w ha) p).unique
                (((dEta_hasDerivAt (U_smooth d ha) p).pow 2).sub
                  (((dEta_hasDerivAt (E_smooth w) p).pow 2).div_const 2))).trans (by ring)) w ha]) w ha] at hd
  exact hd

/-! ## Transport and the two genuine lags -/

noncomputable def XW (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  X p - 2 * axialExponent d.h * p.2 * M d Amp p - coordinateFactor p.2 * dEta (M d Amp) p
noncomputable def W (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := XW d Amp p / X p
noncomputable def Ubar (d : TailData) (Amp : ℝ → ℝ) (p : Point) : ℝ := M d Amp p / X p

noncomputable def angularSource (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -W d Amp p * dY (H w) p - d.h * (1 - 2 * p.2 * U d Amp p) * H w p -
    (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * dEta (H w) p

noncomputable def Sq (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ := angularSource w Amp p / H w p

noncomputable def angularStock (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -(XW d Amp p * H w p) + (1 - d.h) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
    coordinateFactor p.2 * dEta (J w Amp) p + 2 * (d.h - axialExponent d.h) * p.2 * J w Amp p

noncomputable def axialStock (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  -(XW d Amp p * U d Amp p) + axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) +
    4 * d.h * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p +
      X p * (4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p)

noncomputable def Qs (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  angularStock w Amp p / (X p * H w p)
noncomputable def Ns (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ := axialStock w Amp p / X p

theorem XW_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (XW d Amp) :=
  (X_smooth.sub ((contDiff_const.mul contDiff_snd).mul (M_smooth d ha))).sub
    ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (M_smooth d ha)))
theorem W_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (W d Amp) := (XW_smooth d ha).div X_smooth (fun p => (X_pos p).ne')
theorem Ubar_smooth d {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Ubar d Amp) := (M_smooth d ha).div X_smooth (fun p => (X_pos p).ne')

theorem XW_eq_mul_W d Amp p :
    XW d Amp p = X p * W d Amp p := by
  unfold W
  field_simp [(X_pos p).ne']

theorem Ubar_parameter d {Amp} (ha : ContDiff ℝ ∞ Amp) (p : Point) :
    dEta (Ubar d Amp) p = dEta (M d Amp) p / X p := (dEta_hasDerivAt (Ubar_smooth d ha) p).unique
    ((dEta_hasDerivAt (M_smooth d ha) p).div_const (X p))

theorem W_formula d {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    W d Amp p = 1 - 2 * axialExponent d.h * p.2 * Ubar d Amp p -
      coordinateFactor p.2 * dEta (Ubar d Amp) p := by
  rw [Ubar_parameter d ha]
  unfold W XW Ubar
  field_simp [(X_pos p).ne']

theorem XW_hasDerivAt d {Amp} (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => XW d Amp (y, p.2))
      (X p * (1 - 2 * axialExponent d.h * p.2 * U d Amp p -
        coordinateFactor p.2 * dEta (U d Amp) p)) p.1 := by
  convert! (((X_hasDerivAt p).sub ((M_hasDerivAt d ha p).const_mul
      (2 * axialExponent d.h * p.2))).sub
        ((dEta_M_hasDerivAt d ha p).const_mul (coordinateFactor p.2))) using 1
  ring

theorem angularStock_smooth (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (angularStock w Amp) :=
  (((((XW_smooth d ha).mul (H_smooth w)).neg.add
    (contDiff_const.mul (I_smooth w))).sub
      ((contDiff_const.mul contDiff_snd).mul (dEta_smooth (I_smooth w)))).sub
        ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (J_smooth w ha)))).add
          ((contDiff_const.mul contDiff_snd).mul (J_smooth w ha))

theorem axialStock_smooth (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) : ContDiff ℝ ∞ (axialStock w Amp) :=
  (((((XW_smooth d ha).mul (U_smooth d ha)).neg.add
    (contDiff_const.mul ((M_smooth d ha).sub (contDiff_snd.mul (dEta_smooth (M_smooth d ha)))))).add
      ((contDiff_const.mul contDiff_snd).mul (S_smooth w ha))).sub
        ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (S_smooth w ha)))).add
          (X_smooth.mul (((contDiff_const.mul contDiff_snd).mul (Pi_smooth w)).sub
            ((contDiff_const.sub (contDiff_snd.pow 2)).mul (dEta_smooth (Pi_smooth w)))))

theorem Qs_smooth (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Qs w Amp) :=
  (angularStock_smooth w ha).div (X_smooth.mul (H_smooth w))
    (fun p => (mul_pos (X_pos p) (H_pos w p)).ne')
theorem Ns_smooth (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) :
    ContDiff ℝ ∞ (Ns w Amp) :=
  (axialStock_smooth w ha).div X_smooth (fun p => (X_pos p).ne')

theorem angularStock_hasDerivAt (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => angularStock w Amp (y, p.2)) (X p * angularSource w Amp p) p.1 := by
  have hd := (((((XW_hasDerivAt d ha p).mul (dY_hasDerivAt (H_smooth w) p)).neg.add
    ((I_hasDerivAt w p).const_mul (1 - d.h))).sub
      (((show HasDerivAt (fun y => dEta (I w) (y, p.2)) (X p * dEta (H w) p) p.1 by
          have hd := dEta_prefix_hasDerivAt (initialI_smooth d) (angularWeight_smooth w) p
          simp [(fun w p ↦ show dEta (angularWeight w) p = X p * dEta (H w) p by
              unfold angularWeight
              rw [dEta_mul X_smooth (H_smooth w), dEta_X, zero_mul, zero_add]) w] at hd
          exact hd)).const_mul (axialExponent d.h * p.2))).sub
        ((dEta_J_hasDerivAt w ha p).const_mul (coordinateFactor p.2))).add
          ((J_hasDerivAt w ha p).const_mul (2 * (d.h - axialExponent d.h) * p.2))
  change HasDerivAt (fun y => angularStock w Amp (y, p.2)) _ p.1 at hd
  apply hd.congr_deriv
  rw [XW_eq_mul_W]
  unfold angularSource
  ring

/-- Equation (9), with every moment and derivative constructed above. -/
theorem Qs_integrated (w : ResetWitness d K) Amp p :
    Qs w Amp p = -W d Amp p +
      ((1 - d.h) * I w p - axialExponent d.h * p.2 * dEta (I w) p -
        coordinateFactor p.2 * dEta (J w Amp) p +
          2 * (d.h - axialExponent d.h) * p.2 * J w Amp p) / (X p * H w p) := by
  unfold Qs angularStock
  rw [XW_eq_mul_W]
  field_simp [(X_pos p).ne', (H_pos w p).ne'] ; ring

/-- The axial row of (9) for the same corrected fields as `Qs`. -/
theorem Ns_integrated (w : ResetWitness d K) Amp p :
    Ns w Amp p = -W d Amp p * U d Amp p +
      axialExponent d.h * (M d Amp p - p.2 * dEta (M d Amp) p) / X p +
        (4 * d.h * p.2 * S w Amp p - coordinateFactor p.2 * dEta (S w Amp) p) / X p +
          4 * velocityExponent d.h * p.2 * Pi w p - coordinateFactor p.2 * dEta (Pi w) p := by
  unfold Ns axialStock
  rw [XW_eq_mul_W]
  field_simp [(X_pos p).ne'] ; ring

theorem Qs_hasDerivAt (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) p :
    HasDerivAt (fun y => Qs w Amp (y, p.2))
      (Sq w Amp p - (1 + dY (H w) p / H w p) * Qs w Amp p) p.1 := by
  have hd := (angularStock_hasDerivAt w ha p).fun_div
    ((X_hasDerivAt p).fun_mul (dY_hasDerivAt (H_smooth w) p))
      (mul_ne_zero (X_pos p).ne' (H_pos w p).ne')
  change HasDerivAt (fun y => Qs w Amp (y, p.2)) _ p.1 at hd
  apply hd.congr_deriv
  unfold Sq Qs
  field_simp [(X_pos p).ne', (H_pos w p).ne']

/-- The source as printed in (6), with logarithmic derivatives written as ratios. -/
theorem Sq_formula (w : ResetWitness d K) Amp p :
    Sq w Amp p = -W d Amp p * (dY (H w) p / H w p) - d.h * (1 - 2 * p.2 * U d Amp p) -
      (axialExponent d.h * p.2 + coordinateFactor p.2 * U d Amp p) * (dEta (E w) p / E w p) := by
  unfold Sq angularSource
  rw [(fun w p ↦ show dEta (H w) p = exp (p.1 / 2) * dEta (E w) p by
      exact (dEta_hasDerivAt (H_smooth w) p).unique
        ((dEta_hasDerivAt (E_smooth w) p).const_mul (exp (p.1 / 2))))]
  unfold H
  field_simp [(exp_pos (p.1 / 2)).ne', (E_pos w p).ne']

/-! ## The incoming values and the unchanged pre-pulse region -/

theorem E_before (w : ResetWitness d K) eta {y} (hy : y ≤ d.core.endpoint) :
    E w (y, eta) = angular d.core.P d.core.dropLength d.core.lam (y, eta) := by
  rw [E, correctedAngular_unchanged d w.coefficients eta (show y ∉ Ioo (d.releaseStart - 4) d.releaseStart by
      intro h
      linarith [last_four_after_flatten d, flattenEnd_gt_core d, h.1]), finalAngular_before d eta hy]

theorem E_ideal (w : ResetWitness d K) eta {y} (hy : y ≤ 0) :
    E w (y, eta) = d.core.P * shape eta * exp (y / 10) := by
  rw [E_before w eta (hy.trans (SchedulePressure.endpoint_pos d).le)]
  exact angular_ideal d.core.dropLength_pos.le hy

theorem U_ideal d Amp eta {y} (hy : y ≤ 0) :
    U d Amp (y, eta) = 4 * eta := axial_ideal d.core Amp eta hy

theorem U_before_pulse d Amp eta {y} (hy : y ≤ d.core.pulseStart) :
    U d Amp (y, eta) = dropCoefficient d.core.m y * eta := axial_before_pulse d.core Amp eta hy

theorem M_eq_massMoment d Amp y eta :
    M d Amp (y, eta) = massMoment d.core Amp eta y := rfl

@[simp] theorem history_zero initial f eta :
    history initial f (0, eta) = initial eta := by simp [history, ProfileHistories.primitive]

theorem dEta_history_zero {initial} {f : Field}
    (hi : ContDiff ℝ ∞ initial) (hf : ContDiff ℝ ∞ f) eta :
    dEta (history initial f) (0, eta) = deriv initial eta := by
  rw [dEta_prefix hi hf]
  simp [ProfileHistories.primitive]

@[simp] theorem M_zero d Amp eta :
    M d Amp (0, eta) = initialM eta := history_zero _ _ _
@[simp] theorem I_zero (w : ResetWitness d K) eta :
    I w (0, eta) = initialI d eta := history_zero _ _ _
@[simp] theorem J_zero (w : ResetWitness d K) Amp eta :
    J w Amp (0, eta) = initialJ d eta := history_zero _ _ _
@[simp] theorem S_zero (w : ResetWitness d K) Amp eta :
    S w Amp (0, eta) = initialS d eta := history_zero _ _ _
@[simp] theorem Pi_zero (w : ResetWitness d K) eta :
    Pi w (0, eta) = initialPi d eta := history_zero _ _ _
@[simp] theorem X_zero eta : X (0, eta) = 1 := exp_zero
@[simp] theorem H_zero (w : ResetWitness d K) eta : H w (0, eta) = d.core.P * shape eta := by
  simp [H, E_ideal w eta le_rfl, zero_div, exp_zero, one_mul, mul_one]

theorem dEta_J_zero (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) eta :
    dEta (J w Amp) (0, eta) = ((5 / 2) * d.core.P) * shape eta +
      ((5 / 2) * d.core.P * eta) * (shape eta * (-(2 * eta / (1 + eta ^ 2)))) := by
  rw [J, dEta_history_zero (initialJ_smooth d) (transportWeight_smooth w ha)]
  unfold initialJ
  simpa [id_eq, mul_one] using
    (((hasDerivAt_id eta).const_mul ((5 / 2) * d.core.P)).fun_mul
      (shape_hasDerivAt eta)).deriv

/-- The incoming angular lag is fixed by the actual ideal-past integrals. -/
theorem Qs_initial (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) eta :
    Qs w Amp (0, eta) =
      ((3 / 5) * (4 * (1 - 2 * d.h * eta ^ 2) - 1) - d.h * (1 - 8 * eta ^ 2) +
        (axialExponent d.h + 4 * coordinateFactor eta) * eta *
          (2 * eta / (1 + eta ^ 2))) / (8 / 5) := by
  rw [Qs_integrated]
  simp [W, XW, X_zero, M_zero, (fun d {Amp : ℝ → ℝ} (ha : ContDiff ℝ ∞ Amp) eta ↦ show dEta (M d Amp) (0, eta) = 4 by
      rw [M, dEta_history_zero initialM_smooth (massWeight_smooth d ha)]
      unfold initialM
      simpa [id_eq, mul_one] using ((hasDerivAt_id eta).const_mul (4 : ℝ)).deriv) d ha eta, I_zero, (show dEta (I w) (0, eta) = ((5 / 8) * d.core.P) *
   (shape eta * (-(2 * eta / (1 + eta ^ 2)))) by
      rw [I, dEta_history_zero (initialI_smooth d) (angularWeight_smooth w)]
      exact ((shape_hasDerivAt eta).const_mul ((5 / 8) * d.core.P)).deriv),
    J_zero, dEta_J_zero w ha eta, H_zero, one_mul]
  unfold initialM initialI initialJ axialExponent coordinateFactor
  field_simp [(d.core.P_pos.ne'), ((shape_pos eta).ne'), (show (1 : ℝ) + eta ^ 2 ≠ 0 by positivity)] ; ring

/-! ## Exact endpoint cancellation for the common fields -/

theorem U_after_endpoint d Amp eta
    {y} (hy : d.core.endpoint ≤ y) : U d Amp (y, eta) = 0 :=
  axial_after_pulse d.core Amp eta hy

theorem M_after_endpoint d Amp eta
    {y} (hy : d.core.endpoint ≤ y) : M d Amp (y, eta) = 0 :=
  massMoment_after_pulse d.core Amp eta hy

theorem J_after_endpoint (w : ResetWitness d K) Amp eta
    {y} (hy : d.core.endpoint ≤ y) : J w Amp (y, eta) = 0 := by
  have he := (show sqrt 2 * J w Amp (y, eta) = angularMoment d.core Amp eta y by
      unfold J history ProfileHistories.primitive angularMoment
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      · unfold initialJ
        ring
      · apply intervalIntegral.integral_congr
        intro t _
        dsimp
        rw [(fun w Amp (y eta : ℝ) ↦ show transportWeight w Amp (y, eta) = exp (3 * y / 2) *
            angular d.core.P d.core.dropLength d.core.lam (y, eta) * U d Amp (y, eta) by
            calc
              _ = angularWeight w (y, eta) * U d Amp (y, eta) := by
                unfold transportWeight angularWeight
                ring
              _ = exp (3 * y / 2) * (E w (y, eta) * U d Amp (y, eta)) := by
                rw [angularWeight_eq]
                ring
              _ = _ := by rw [(fun w Amp (y eta : ℝ) ↦ show E w (y, eta) * U d Amp (y, eta) =
                  angular d.core.P d.core.dropLength d.core.lam (y, eta) * U d Amp (y, eta) by
                  by_cases hy : y ≤ d.core.endpoint
                  · rw [E_before w eta hy]
                  · rw [U_after_endpoint d Amp eta (le_of_not_ge hy)]
                    simp)]; ring)]
        unfold U
        ring)
  rw [angularMoment_after_pulse d.core Amp eta hy] at he
  exact (mul_eq_zero.1 he).resolve_left (sqrt_pos.2 (by norm_num)).ne'

theorem dEta_M_after_endpoint d {Amp} (ha : ContDiff ℝ ∞ Amp) eta
    {y} (hy : d.core.endpoint ≤ y) : dEta (M d Amp) (y, eta) = 0 := by simp_all [dEta_eq_deriv (M_smooth d ha), dEta_eq_deriv, M_smooth, M_after_endpoint, deriv_const]

theorem dEta_J_after_endpoint (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) eta {y} (hy : d.core.endpoint ≤ y) :
    dEta (J w Amp) (y, eta) = 0 := by simp_all [dEta_eq_deriv (J_smooth w ha), dEta_eq_deriv, J_smooth, J_after_endpoint, deriv_const]

theorem W_after_endpoint d {Amp} (ha : ContDiff ℝ ∞ Amp) eta
    {y} (hy : d.core.endpoint ≤ y) : W d Amp (y, eta) = 1 := by
  simp [W, XW, M_after_endpoint d Amp eta hy, dEta_M_after_endpoint d ha eta hy, (X_pos _).ne']

theorem Qs_after_endpoint (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) eta {y} (hy : d.core.endpoint ≤ y) :
    Qs w Amp (y, eta) = -1 +
      ((1 - d.h) * I w (y, eta) - axialExponent d.h * eta * dEta (I w) (y, eta)) /
        (exp (3 * y / 2) * E w (y, eta)) := by
  rw [Qs_integrated, W_after_endpoint d ha eta hy, J_after_endpoint w Amp eta hy,
    dEta_J_after_endpoint w ha eta hy]
  have he := angularWeight_eq w (y, eta)
  change X (y, eta) * H w (y, eta) = _ at he
  rw [he]
  ring

theorem Ns_after_endpoint (w : ResetWitness d K) {Amp}
    (ha : ContDiff ℝ ∞ Amp) eta {y} (hy : d.core.endpoint ≤ y) :
    Ns w Amp (y, eta) =
      (4 * d.h * eta * S w Amp (y, eta) - coordinateFactor eta * dEta (S w Amp) (y, eta)) /
        exp y + 4 * velocityExponent d.h * eta * Pi w (y, eta) -
          coordinateFactor eta * dEta (Pi w) (y, eta) := by
  rw [Ns_integrated, U_after_endpoint d Amp eta hy, M_after_endpoint d Amp eta hy,
    dEta_M_after_endpoint d ha eta hy]
  simp [X, mul_zero, sub_zero, zero_div, zero_add]

/-! ## Identification with actual improper past integrals -/

theorem past_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : IntegrableOn f (Iic (0 : ℝ))) y : IntegrableOn f (Iic y) := by
  by_cases hy : 0 ≤ y
  · rw [← Iic_union_Ioc_eq_Iic hy]
    exact h0.union hf.integrableOn_Ioc
  · exact h0.mono_set (Iic_subset_Iic.2 (le_of_not_ge hy))

theorem past_integral {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : IntegrableOn f (Iic (0 : ℝ))) y :
    (∫ t in Iic y, f t) = (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t := by grind [intervalIntegral.integral_Iic_sub_Iic, past_integrable]

theorem exponential_past {f} a b (hb : 0 < b)
    (he : ∀ y ≤ 0, f y = a * exp (b * y)) :
    IntegrableOn f (Iic (0 : ℝ)) ∧ (∫ t in Iic (0 : ℝ), f t) = a / b := by
  refine ⟨IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hb 0).const_mul a)
    (fun t ht => (he t ht).symm) measurableSet_Iic, ?_⟩
  calc
    _ = ∫ t in Iic (0 : ℝ), a * exp (b * t) :=
      setIntegral_congr_fun measurableSet_Iic (fun t ht => he t ht)
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Iic hb]; simp [div_eq_mul_inv]

theorem mass_past d Amp eta :
    IntegrableOn (fun y => massWeight d Amp (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), massWeight d Amp (y, eta)) = initialM eta := by
  have he := exponential_past (f := fun y => massWeight d Amp (y, eta)) (4 * eta) 1 (by norm_num) ?_
  · simpa [initialM] using he
  · intro y hy
    unfold massWeight
    rw [U_ideal d Amp eta hy]
    simp [X, mul_comm]

theorem angularWeight_ideal (w : ResetWitness d K) eta {y} (hy : y ≤ 0) :
    angularWeight w (y, eta) = (d.core.P * shape eta) * exp ((8 / 5 : ℝ) * y) := by
  rw [angularWeight_eq, E_ideal w eta hy]
  calc
    _ = (d.core.P * shape eta) * (exp (3 * y / 2) * exp (y / 10)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem angular_past (w : ResetWitness d K) eta :
    IntegrableOn (fun y => angularWeight w (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), angularWeight w (y, eta)) = initialI d eta := by
  have he := exponential_past (f := fun y => angularWeight w (y, eta))
    (d.core.P * shape eta) (8 / 5) (by norm_num) (fun y hy => angularWeight_ideal w eta hy)
  refine ⟨he.1, he.2.trans ?_⟩
  unfold initialI
  ring

theorem transport_past (w : ResetWitness d K) Amp eta :
    IntegrableOn (fun y => transportWeight w Amp (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), transportWeight w Amp (y, eta)) = initialJ d eta := by
  have he := exponential_past (f := fun y => transportWeight w Amp (y, eta))
    (4 * eta * (d.core.P * shape eta)) (8 / 5) (by norm_num) ?_
  · refine ⟨he.1, he.2.trans ?_⟩
    unfold initialJ
    ring
  · intro y hy
    rw [(show transportWeight w Amp (y, eta) = U d Amp (y, eta) * angularWeight w (y, eta) by
        unfold transportWeight angularWeight
        ring), U_ideal d Amp eta hy, angularWeight_ideal w eta hy]
    ring

theorem weighted_square_ideal (w : ResetWitness d K) b eta {y} (hy : y ≤ 0) :
    exp (b * y) * E w (y, eta) ^ 2 / 2 =
      (d.core.P ^ 2 * shape eta ^ 2 / 2) * exp ((b + 1 / 5) * y) := by
  rw [E_ideal w eta hy]
  simp [mul_pow]
  rw [pow_two (exp _), ← exp_add]
  calc
    _ = (d.core.P ^ 2 * shape eta ^ 2 / 2) *
        (exp (b * y) * exp (y / 10 + y / 10)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem energy_past (w : ResetWitness d K) Amp eta :
    IntegrableOn (fun y => energyWeight w Amp (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), energyWeight w Amp (y, eta)) = initialS d eta := by
  have hu := exponential_past (f := fun y => exp y * U d Amp (y, eta) ^ 2)
    (16 * eta ^ 2) 1 (by norm_num) (by
      intro y hy
      rw [U_ideal d Amp eta hy, one_mul]
      ring)
  have he := exponential_past (f := fun y => exp y * E w (y, eta) ^ 2 / 2)
    (d.core.P ^ 2 * shape eta ^ 2 / 2) (6 / 5) (by norm_num) (by
      intro y hy
      simpa only [one_mul, show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] using
        weighted_square_ideal w 1 eta hy)
  rw [(show (fun y => energyWeight w Amp (y, eta)) =
      (fun y => exp y * U d Amp (y, eta) ^ 2 - exp y * E w (y, eta) ^ 2 / 2) by
      funext y
      unfold energyWeight X energyDensity
      ring)]
  refine ⟨hu.1.sub he.1, ?_⟩
  rw [integral_sub hu.1 he.1, hu.2, he.2]
  unfold initialS
  ring

theorem pressure_past (w : ResetWitness d K) eta :
    IntegrableOn (fun y => pressureWeight w (y, eta)) (Iic (0 : ℝ)) ∧
      (∫ y in Iic (0 : ℝ), pressureWeight w (y, eta)) =
        (5 / 2) * d.core.P ^ 2 * shape eta ^ 2 := by
  have he := exponential_past (f := fun y => pressureWeight w (y, eta))
    (d.core.P ^ 2 * shape eta ^ 2 / 2) (1 / 5) (by norm_num) (by
      intro y hy
      simpa [pressureWeight] using weighted_square_ideal w 0 eta hy)
  exact ⟨he.1, he.2.trans (by ring)⟩

theorem M_eq_integral d {Amp} (ha : ContDiff ℝ ∞ Amp) y eta :
    M d Amp (y, eta) = ∫ t in Iic y, exp t * U d Amp (t, eta) := by
  have he := past_integral (f := fun t => massWeight d Amp (t, eta))
    ((massWeight_smooth d ha).continuous.comp (continuous_id.prodMk continuous_const))
    (mass_past d Amp eta).1 y
  rw [(mass_past d Amp eta).2] at he
  exact he.symm

theorem I_eq_integral (w : ResetWitness d K) y eta :
    I w (y, eta) = ∫ t in Iic y, exp (3 * t / 2) * E w (t, eta) := by
  rw [(funext (fun t => (angularWeight_eq w (t, eta)).symm) : (fun t => exp (3 * t / 2) * E w (t, eta)) =
      (fun t => angularWeight w (t, eta)))]
  have hi := past_integral (f := fun t => angularWeight w (t, eta))
    ((angularWeight_smooth w).continuous.comp (continuous_id.prodMk continuous_const))
    (angular_past w eta).1 y
  rw [(angular_past w eta).2] at hi
  exact hi.symm

theorem J_eq_integral (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) y eta :
    J w Amp (y, eta) = ∫ t in Iic y, exp (3 * t / 2) * E w (t, eta) * U d Amp (t, eta) := by
  rw [(show (fun t => exp (3 * t / 2) * E w (t, eta) * U d Amp (t, eta)) =
      (fun t => transportWeight w Amp (t, eta)) by
      funext t
      have hi := angularWeight_eq w (t, eta)
      dsimp at hi
      rw [← hi]
      unfold angularWeight transportWeight
      ring)]
  have hi := past_integral (f := fun t => transportWeight w Amp (t, eta))
    ((transportWeight_smooth w ha).continuous.comp (continuous_id.prodMk continuous_const))
    (transport_past w Amp eta).1 y
  rw [(transport_past w Amp eta).2] at hi
  exact hi.symm

theorem S_eq_integral (w : ResetWitness d K) {Amp} (ha : ContDiff ℝ ∞ Amp) y eta :
    S w Amp (y, eta) = ∫ t in Iic y, exp t * (U d Amp (t, eta) ^ 2 - E w (t, eta) ^ 2 / 2) := by
  have hi := past_integral (f := fun t => energyWeight w Amp (t, eta))
    ((energyWeight_smooth w ha).continuous.comp (continuous_id.prodMk continuous_const))
    (energy_past w Amp eta).1 y
  rw [(energy_past w Amp eta).2] at hi
  exact hi.symm

theorem Pi_eq_past_integral (w : ResetWitness d K) y eta :
    Pi w (y, eta) = SchedulePressure.axisPressure d eta +
      ∫ t in Iic y, E w (t, eta) ^ 2 / 2 := by
  have hi := past_integral (f := fun t => pressureWeight w (t, eta))
    ((pressureWeight_smooth w).continuous.comp (continuous_id.prodMk continuous_const))
    (pressure_past w eta).1 y
  rw [(pressure_past w eta).2] at hi
  change Pi w (y, eta) = SchedulePressure.axisPressure d eta +
    ∫ t in Iic y, pressureWeight w (t, eta)
  rw [hi]
  unfold Pi history ProfileHistories.primitive initialPi
  ring

/-! ## The same corrected field fixes the canonical pressure -/

theorem E_square_integrable (w : ResetWitness d K) eta :
    Integrable (fun y => E w (y, eta) ^ 2) := by
  let changeE : ℝ → ℝ := fun y => E w (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2
  convert! (((((E_smooth w).continuous.comp (continuous_id.prodMk continuous_const)).pow 2).sub
        (((finalAngular_contDiff d).continuous.comp (continuous_id.prodMk continuous_const)).pow 2) : Continuous changeE).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (show support changeE ⊆ Icc (d.releaseStart - 4) d.releaseStart by
          intro y hy
          by_contra hn
          apply hy
          simp [changeE, E, correctedAngular_unchanged d w.coefficients eta (fun hm => hn ⟨hm.1.le, hm.2.le⟩ : y ∉ Ioo (d.releaseStart - 4) d.releaseStart)]))).add (SchedulePressure.angular_square_integrable d eta) using 1
  funext y
  dsimp [changeE]
  ring

theorem Pi_eq_future_integral (w : ResetWitness d K) y eta :
    Pi w (y, eta) = -(1 / 2 : ℝ) * ∫ t in Ioi y, E w (t, eta) ^ 2 := by
  have hi := E_square_integrable w eta
  have hs := intervalIntegral.integral_Iic_add_Ioi
    (hi.integrableOn (s := Iic y)) (hi.integrableOn (s := Ioi y))
  have he := (show (∫ y, E w (y, eta) ^ 2) = ∫ y, finalAngular d (y, eta) ^ 2 by
      have he := w.pressure_neutral eta
      change (∫ y, E w (y, eta) ^ 2 - finalAngular d (y, eta) ^ 2) = 0 at he
      rw [integral_sub (E_square_integrable w eta) (SchedulePressure.angular_square_integrable d eta)] at he
      linarith)
  rw [Pi_eq_past_integral, integral_div]
  unfold SchedulePressure.axisPressure
  linarith

noncomputable def shapeRate (eta : ℝ) : ℝ := 2 * eta / (1 + eta ^ 2)

/-! ## The ideal past also fixes the source primitives -/

/-! ## Entrance-radius factors -/

noncomputable def physicalX (XR : ℝ) (p : Point) : ℝ := XR * X p
noncomputable def p1 (XR : ℝ) (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  physicalX XR p * Qs w Amp p / (1 - 2 * d.h * p.2 ^ 2)
noncomputable def p2 (XR : ℝ) (w : ResetWitness d K) (Amp : ℝ → ℝ) (p : Point) : ℝ :=
  physicalX XR p * Ns w Amp p / ((1 - 2 * d.h * p.2 ^ 2) * E w p)

theorem p1_dilation XR (w : ResetWitness d K) Amp p :
    p1 XR w Amp p = XR * p1 1 w Amp p := by
  unfold p1 physicalX
  ring

end NavierStokes.OutgoingHistories
