module

public import NavierStokes.MeanResidual
public import NavierStokes.MeanMomentBounds
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Batteries.Tactic.Init
public import Init.BinderPredicates
public import Init.ByCases
public import Init.Classical
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.MetaTypes
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.SizeOf
public import NavierStokes.PressureStream
public import NavierStokes.WeightedClasses

@[expose] public section

/-!
# Changes of the literal mean equations under an actual mean increment

The differential operators below are genuine graph derivatives.  The
nonlinear fields are the products in equation (32), including every old/new
mean cross term.  The unchanged wave covariance and virtual flux cancel
only after an exact residual-difference identity.
-/

noncomputable section

namespace NavierStokes.MeanIncrementBounds

open Set Filter WeightedClasses
open scoped ContDiff Topology

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev Field (D : Type) := ℕ → D → ℝ

structure Triple (D : Type) where
  radial : Field D
  angular : Field D
  axial : Field D

noncomputable def updated (m h : Triple D) : Triple D :=
  ⟨m.radial + h.radial, m.angular + h.angular, m.axial + h.axial⟩

structure Operators (D : Type) where
  epsilon : ℕ → ℝ
  radialFrequency : ℕ → ℝ
  fastCoefficient : ℕ → ℝ
  radius : D → ℝ
  radialProfile : D → ℝ
  eR : D
  eZ : D
  eT : D
  vR : D
  vT : D

namespace Operators

noncomputable def invRadius (o : Operators D) : Field D := fun _ x => (o.radius x)⁻¹

noncomputable def dr (o : Operators D) (f : Field D) : Field D :=
  graphDerivative o.radialFrequency o.radialProfile o.eR o.vR f

noncomputable def dz (o : Operators D) (f : Field D) : Field D :=
  fun n x => o.epsilon n * fderiv ℝ (f n) x o.eZ

noncomputable def slowTime (o : Operators D) (f : Field D) : Field D :=
  fun n x => -(o.epsilon n * fderiv ℝ (f n) x o.eT)

noncomputable def fastTime (o : Operators D) (f : Field D) : Field D :=
  fun n x => o.fastCoefficient n * fderiv ℝ (f n) x o.vT

noncomputable def time (o : Operators D) (f : Field D) : Field D :=
  o.slowTime f + o.fastTime f

noncomputable def radialDiv (o : Operators D) (c : ℝ) (f : Field D) : Field D :=
  o.dr f + c • (o.invRadius * f)

/-- The connection parameter is one for radial/angular velocity, zero axially. -/
noncomputable def viscosity (o : Operators D) (c : ℝ) (f : Field D) : Field D :=
  fun n x => o.epsilon n *
    (o.dr (o.dr f) n x + o.invRadius n x * o.dr f n x +
      o.dz (o.dz f) n x - c * (o.invRadius n x * (o.invRadius n x * f n x)))

end Operators

def SmoothOn (U : Set D) (f : Field D) : Prop := ∀ n, ContDiffOn ℝ ∞ (f n) U
def Agree (U : Set D) (f g : Field D) : Prop := ∀ n, EqOn (f n) (g n) U

namespace SmoothOn
variable {U : Set D} {f g : Field D}

theorem add (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f + g) :=
  fun n => (hf n).add (hg n)

theorem mul (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f * g) :=
  fun n => (hf n).mul (hg n)

theorem neg (hf : SmoothOn U f) : SmoothOn U (-f) := fun n => (hf n).neg

theorem sub (hf : SmoothOn U f) (hg : SmoothOn U g) : SmoothOn U (f - g) :=
  hf.add hg.neg

theorem smul (hf : SmoothOn U f) (c : ℝ) : SmoothOn U (c • f) :=
  fun n => (hf n).const_smul c

theorem directional (hf : SmoothOn U f) (hU : IsOpen U) v :
    SmoothOn U (fun n x => fderiv ℝ (f n) x v) := by
  intro n
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 (hf n)).2.clm_apply contDiffOn_const

theorem at_point (hf : SmoothOn U f) (hU : IsOpen U) n {x} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (f n) x := (hf n).contDiffAt (hU.mem_nhds hx)

theorem dr (hf : SmoothOn U f) (hU : IsOpen U) (o : Operators D)
    (ha : ContDiffOn ℝ ∞ o.radialProfile U) : SmoothOn U (o.dr f) := by
  intro n
  exact ((hf.directional hU o.eR) n).add
    ((ha.mul ((hf.directional hU o.vR) n)).const_smul (o.radialFrequency n))

theorem dz (hf : SmoothOn U f) (hU : IsOpen U) (o : Operators D) :
    SmoothOn U (o.dz f) := fun n => ((hf.directional hU o.eZ) n).const_smul (o.epsilon n)

end SmoothOn

theorem agree_fderiv {U} (hU : IsOpen U) {f g} (h : Agree U f g)
    n {x : D} (hx : x ∈ U) : fderiv ℝ (f n) x = fderiv ℝ (g n) x := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact h n hy

theorem class_congr {s} {w} {α} {f g : Field D}
    (hf : MemClass s w α f) (h : Agree s.domain g f) : MemClass s w α g := by
  refine ⟨hf.weight_nonneg, fun n => (hf.smooth n).congr (h n), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  rw [(show iteratedFDeriv ℝ j (g n) x = iteratedFDeriv ℝ j (f n) x by
      rw [← iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx,
        ← iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx]
      exact iteratedFDerivWithin_congr (h n) hx j)]
  exact hb n x hx j hj

namespace Operators

theorem dr_congr {U} (hU : IsOpen U) (o : Operators D)
    {f g} (h : Agree U f g) : Agree U (o.dr f) (o.dr g) := by
  intro n x hx
  simp [dr, graphDerivative, agree_fderiv hU h n hx]

theorem dr_add {U} (hU : IsOpen U) (o : Operators D)
    {f g} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.dr (f + g)) (o.dr f + o.dr g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp [dr, graphDerivative, Pi.add_apply, hd, _root_.add_apply,
    smul_eq_mul]
  ring

theorem dz_add {U} (hU : IsOpen U) (o : Operators D)
    {f g} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.dz (f + g)) (o.dz f + o.dz g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp [dz, Pi.add_apply, hd, _root_.add_apply]
  ring

theorem dz_congr {U} (hU : IsOpen U) (o : Operators D)
    {f g} (h : Agree U f g) : Agree U (o.dz f) (o.dz g) := by
  intro n x hx
  simp [dz, agree_fderiv hU h n hx]

theorem time_add {U} (hU : IsOpen U) (o : Operators D)
    {f g} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.time (f + g)) (o.time f + o.time g) := by
  intro n x hx
  have hd := fderiv_fun_add ((hf.at_point hU n hx).differentiableAt (by simp))
    ((hg.at_point hU n hx).differentiableAt (by simp))
  change fderiv ℝ (f n + g n) x = _ at hd
  simp [time, slowTime, fastTime, Pi.add_apply, hd, _root_.add_apply]
  ring

theorem radialDiv_add {U} (hU : IsOpen U) (o : Operators D) c
    {f g} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.radialDiv c (f + g)) (o.radialDiv c f + o.radialDiv c g) := by
  intro n x hx
  simp [radialDiv, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    o.dr_add hU hf hg n hx]
  ring

theorem viscosity_add {U} (hU : IsOpen U) (o : Operators D)
    (ha : ContDiffOn ℝ ∞ o.radialProfile U) c
    {f g} (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.viscosity c (f + g)) (o.viscosity c f + o.viscosity c g) := by
  intro n x hx
  have hrr := o.dr_congr hU (o.dr_add hU hf hg) n hx
  rw [o.dr_add hU (hf.dr hU o ha) (hg.dr hU o ha) n hx] at hrr
  have hzz := o.dz_congr hU (o.dz_add hU hf hg) n hx
  rw [o.dz_add hU (hf.dz hU o) (hg.dz hU o) n hx] at hzz
  simp [viscosity, Pi.add_apply, hrr, hzz, o.dr_add hU hf hg n hx]
  ring

end Operators

structure OperatorBounds (s : StripData D) (o : Operators D) (κ : ℝ) : Prop where
  epsilon_eq : o.epsilon = s.epsilon
  radialProfile : UnweightedClass s 0 (fun _ => o.radialProfile)
  invRadius : UnweightedClass s 0 o.invRadius
  radialFrequency : BandBound s (-κ) o.radialFrequency
  fastCoefficient : BandBound s 0 o.fastCoefficient
  kappa_nonneg : 0 ≤ κ
  weight_le_one : ∀ x ∈ s.domain, s.zeta x ≤ 1

namespace Class

theorem neg {s} {α} {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (-f) := by
  have h := hf.map (-ContinuousLinearMap.id ℝ ℝ)
  simp [_root_.neg_apply] at h
  exact h

theorem sub {s} {α} {f g : Field D}
    (hf : MeanClass s α f) (hg : MeanClass s α g) : MeanClass s α (f - g) := by
  have h := hf.add (neg hg)
  simp [sub_eq_add_neg] at h ⊢
  exact h

theorem smul {s} {α} {f : Field D} (hf : MeanClass s α f) (c : ℝ) :
    MeanClass s α (c • f) := by
  have h := hf.map (c • ContinuousLinearMap.id ℝ ℝ)
  simp [_root_.smul_apply, ContinuousLinearMap.id_apply] at h
  exact h

theorem product {s} {α β} {f g : Field D}
    (hf : MeanClass s α f) (hg : MeanClass s β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) : MeanClass s (α + β) (f * g) := hf.bilinear hg hζ (ContinuousLinearMap.lsmul ℝ ℝ)

theorem coefficient_mul {s} {α β} {f g : Field D}
    (hf : UnweightedClass s α f) (hg : MeanClass s β g) :
    MeanClass s (α + β) (f * g) := by
  have h := hf.mul hg
  simp [one_mul] at h
  exact h

theorem mul_coefficient {s} {α β} {f g : Field D}
    (hf : MeanClass s α f) (hg : UnweightedClass s β g) :
    MeanClass s (α + β) (f * g) := by
  have h := hf.mul hg
  simp [mul_one] at h
  exact h

end Class

namespace OperatorBounds
variable {s : StripData D} {o : Operators D} {κ α : ℝ}

theorem epsilon (ho : OperatorBounds s o κ) : BandBound s 1 o.epsilon := by
  rw [ho.epsilon_eq]
  simpa [Real.rpow_one] using bandBound_rpow s 1

theorem dr (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α - κ) (o.dr f) :=
  hf.graphDerivative ho.radialProfile ho.radialFrequency ho.kappa_nonneg o.eR o.vR

theorem dz (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α + 1) (o.dz f) := by
  have h := (hf.directional o.eZ).band_smul ho.epsilon
  simp [smul_eq_mul] at h
  exact h

theorem slowTime (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s (α + 1) (o.slowTime f) := by
  have h := Class.neg ((hf.directional o.eT).band_smul ho.epsilon)
  simp [smul_eq_mul] at h
  exact h

theorem fastTime (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.fastTime f) := by
  have h := (hf.directional o.vT).band_smul ho.fastCoefficient
  simp [add_zero] at h
  exact h

theorem time (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.time f) :=
  ((ho.slowTime hf).mono_exponent (by linarith)).add (ho.fastTime hf)

theorem inv_mul (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) :
    MeanClass s α (o.invRadius * f) := by
  simpa [zero_add] using Class.coefficient_mul ho.invRadius hf

theorem radialDiv (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) c :
    MeanClass s (α - κ) (o.radialDiv c f) :=
  (ho.dr hf).add ((Class.smul (ho.inv_mul hf) c).mono_exponent
    (sub_le_self α ho.kappa_nonneg))

theorem viscosity (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) c :
    MeanClass s (α + 1 - 2 * κ) (o.viscosity c f) := by
  convert! ((Class.sub (((show MeanClass s (α - 2 * κ) (o.dr (o.dr f)) by
      convert! ho.dr (ho.dr hf) using 1
      ring).add ((ho.inv_mul (ho.dr hf)).mono_exponent (by linarith [ho.kappa_nonneg]) : MeanClass s (α - 2 * κ) (o.invRadius * o.dr f))).add ((ho.dz (ho.dz hf)).mono_exponent (by linarith [ho.kappa_nonneg]) : MeanClass s (α - 2 * κ) (o.dz (o.dz f)))) ((Class.smul (ho.inv_mul (ho.inv_mul hf)) c).mono_exponent
      (by linarith [ho.kappa_nonneg]) : MeanClass s (α - 2 * κ) (c • (o.invRadius * (o.invRadius * f))))).band_smul ho.epsilon) using 1
  ring

end OperatorBounds

noncomputable def thetaRadial (b m : Triple D) : Field D :=
  b.radial * m.angular + m.radial * b.angular + m.radial * m.angular

noncomputable def thetaAxial (b m : Triple D) : Field D :=
  b.axial * m.angular + b.angular * m.axial + m.axial * m.angular

noncomputable def axialRadial (b m : Triple D) : Field D :=
  b.radial * m.axial + m.radial * b.axial + m.radial * m.axial

noncomputable def axialAxial (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.axial * m.axial) + m.axial * m.axial

noncomputable def radialRadial (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.radial * m.radial) + m.radial * m.radial

noncomputable def radialAngular (b m : Triple D) : Field D :=
  (2 : ℝ) • (b.angular * m.angular) + m.angular * m.angular

noncomputable def thetaResidual (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) (T : Field D) : Field D :=
  o.time m.angular + o.radialDiv 2 (thetaRadial b m + W 0 1) +
    o.dz (thetaAxial b m + W 2 1) - o.viscosity 1 m.angular - o.radialDiv 2 T

noncomputable def axialResidual (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) (p T : Field D) : Field D :=
  o.time m.axial + o.radialDiv 1 (axialRadial b m + W 0 2) +
    o.dz (axialAxial b m + W 2 2 + p) - o.viscosity 0 m.axial - o.radialDiv 1 T

noncomputable def gr (o : Operators D) (b m : Triple D)
    (W : Fin 3 → Fin 3 → Field D) : Field D :=
  -(o.time m.radial + o.radialDiv 1 (radialRadial b m + W 0 0) +
    o.dz (axialRadial b m + W 2 0) -
    o.invRadius * (radialAngular b m + W 1 1) - o.viscosity 1 m.radial)

noncomputable def deltaThetaRadial (b m h : Triple D) : Field D :=
  b.radial * h.angular + h.radial * b.angular + m.radial * h.angular +
    h.radial * m.angular + h.radial * h.angular

noncomputable def deltaThetaAxial (b m h : Triple D) : Field D :=
  b.axial * h.angular + b.angular * h.axial + m.axial * h.angular +
    h.axial * m.angular + h.axial * h.angular

noncomputable def deltaAxialRadial (b m h : Triple D) : Field D :=
  b.radial * h.axial + h.radial * b.axial + m.radial * h.axial +
    h.radial * m.axial + h.radial * h.axial

noncomputable def deltaAxialAxial (b m h : Triple D) : Field D :=
  (2 : ℝ) • (b.axial * h.axial) + (2 : ℝ) • (m.axial * h.axial) + h.axial * h.axial

noncomputable def deltaRadialRadial (b m h : Triple D) : Field D :=
  (2 : ℝ) • (b.radial * h.radial) + (2 : ℝ) • (m.radial * h.radial) + h.radial * h.radial

noncomputable def radialAngularRemainder (m h : Triple D) : Field D :=
  (2 : ℝ) • (m.angular * h.angular) + h.angular * h.angular

noncomputable def leadingRadial (o : Operators D) (b h : Triple D) : Field D :=
  o.invRadius * ((2 : ℝ) • (b.angular * h.angular))

noncomputable def radialRemainder (o : Operators D) (b m h : Triple D) : Field D :=
  -o.time h.radial - o.radialDiv 1 (deltaRadialRadial b m h) -
    o.dz (deltaAxialRadial b m h) + o.invRadius * radialAngularRemainder m h +
    o.viscosity 1 h.radial

noncomputable def thetaRemainder (o : Operators D) (b m h : Triple D) : Field D :=
  o.slowTime h.angular + o.radialDiv 2 (deltaThetaRadial b m h) +
    o.dz (deltaThetaAxial b m h) - o.viscosity 1 h.angular

noncomputable def axialRemainder (o : Operators D) (b m h : Triple D)
    (δp : Field D) : Field D :=
  o.slowTime h.axial + o.radialDiv 1 (deltaAxialRadial b m h) +
    o.dz (deltaAxialAxial b m h + δp) - o.viscosity 0 h.axial

structure BaseBounds (s : StripData D) (b : Triple D) : Prop where
  radial : UnweightedClass s 1 b.radial
  angular : UnweightedClass s 0 b.angular
  axial : UnweightedClass s 0 b.axial

structure CumulativeBounds (s : StripData D) (m : Triple D) : Prop where
  radial : MeanClass s (19 / 10) m.radial
  angular : MeanClass s (9 / 10) m.angular
  axial : MeanClass s (9 / 10) m.axial

structure IncrementBounds (s : StripData D) (H : ℝ) (h : Triple D) : Prop where
  radial : MeanClass s (H + 1) h.radial
  angular : MeanClass s H h.angular
  axial : MeanClass s H h.axial

section Bounds
variable {s : StripData D} {o : Operators D} {κ H : ℝ} {b m h : Triple D}
  (ho : OperatorBounds s o κ) (hb : BaseBounds s b) (hm : CumulativeBounds s m)
  (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H)

include ho hb hm hh hH in
theorem deltaThetaRadial_mem : MeanClass s (H + 1) (deltaThetaRadial b m h) := (((((Class.coefficient_mul hb.radial hh.angular).mono_exponent (show H + 1 ≤ 1 + H by linarith)).add ((Class.mul_coefficient hh.radial hb.angular).mono_exponent (show H + 1 ≤ (H + 1) + 0 by simp))).add ((Class.product hm.radial hh.angular ho.weight_le_one).mono_exponent
      (show H + 1 ≤ 19 / 10 + H by linarith))).add ((Class.product hh.radial hm.angular ho.weight_le_one).mono_exponent
      (show H + 1 ≤ (H + 1) + 9 / 10 by linarith))).add ((Class.product hh.radial hh.angular ho.weight_le_one).mono_exponent
      (show H + 1 ≤ (H + 1) + H by linarith))

include ho hb hm hh hH in
theorem deltaThetaAxial_mem : MeanClass s H (deltaThetaAxial b m h) := (((((Class.coefficient_mul hb.axial hh.angular).mono_exponent (show H ≤ 0 + H by simp)).add ((Class.coefficient_mul hb.angular hh.axial).mono_exponent (show H ≤ 0 + H by simp))).add ((Class.product hm.axial hh.angular ho.weight_le_one).mono_exponent
      (show H ≤ 9 / 10 + H by linarith))).add ((Class.product hh.axial hm.angular ho.weight_le_one).mono_exponent
      (show H ≤ H + 9 / 10 by linarith))).add ((Class.product hh.axial hh.angular ho.weight_le_one).mono_exponent
      (show H ≤ H + H by linarith))

include ho hb hm hh hH in
theorem deltaAxialRadial_mem : MeanClass s (H + 1) (deltaAxialRadial b m h) := (((((Class.coefficient_mul hb.radial hh.axial).mono_exponent (show H + 1 ≤ 1 + H by linarith)).add ((Class.mul_coefficient hh.radial hb.axial).mono_exponent (show H + 1 ≤ (H + 1) + 0 by simp))).add ((Class.product hm.radial hh.axial ho.weight_le_one).mono_exponent
      (show H + 1 ≤ 19 / 10 + H by linarith))).add ((Class.product hh.radial hm.axial ho.weight_le_one).mono_exponent
      (show H + 1 ≤ (H + 1) + 9 / 10 by linarith))).add ((Class.product hh.radial hh.axial ho.weight_le_one).mono_exponent
      (show H + 1 ≤ (H + 1) + H by linarith))

include ho hb hm hh hH in
theorem deltaAxialAxial_mem : MeanClass s H (deltaAxialAxial b m h) := ((Class.smul ((Class.coefficient_mul hb.axial hh.axial).mono_exponent
      (show H ≤ 0 + H by simp)) 2).add (Class.smul ((Class.product hm.axial hh.axial ho.weight_le_one).mono_exponent
      (show H ≤ 9 / 10 + H by linarith)) 2)).add ((Class.product hh.axial hh.axial ho.weight_le_one).mono_exponent
      (show H ≤ H + H by linarith))

include ho hb hm hh hH in
theorem deltaRadialRadial_mem : MeanClass s (H + 2) (deltaRadialRadial b m h) := ((Class.smul ((Class.coefficient_mul hb.radial hh.radial).mono_exponent
      (show H + 2 ≤ 1 + (H + 1) by linarith)) 2).add (Class.smul ((Class.product hm.radial hh.radial ho.weight_le_one).mono_exponent
      (show H + 2 ≤ 19 / 10 + (H + 1) by linarith)) 2)).add ((Class.product hh.radial hh.radial ho.weight_le_one).mono_exponent
      (show H + 2 ≤ (H + 1) + (H + 1) by linarith))

include ho hm hh hH in
theorem radialAngularRemainder_mem : MeanClass s (H + 9 / 10) (radialAngularRemainder m h) := (Class.smul ((Class.product hm.angular hh.angular ho.weight_le_one).mono_exponent
      (show H + 9 / 10 ≤ 9 / 10 + H by linarith)) 2).add ((Class.product hh.angular hh.angular ho.weight_le_one).mono_exponent
      (show H + 9 / 10 ≤ H + H by linarith))

include ho hb hh in
theorem leadingRadial_mem : MeanClass s H (leadingRadial o b h) := by
  apply ho.inv_mul
  exact Class.smul ((Class.coefficient_mul hb.angular hh.angular).mono_exponent
    (show H ≤ 0 + H by simp)) 2

include ho hb hm hh hH in
/-- Every non-leading term of the actual radial pressure-source change has
the stronger defect exponent. This includes fast time on the radial stream. -/
theorem radialRemainder_mem :
    MeanClass s (H + 9 / 10 - 2 * κ) (radialRemainder o b m h) := ((Class.sub (Class.sub (Class.neg ((ho.time hh.radial).mono_exponent
      (show H + 9 / 10 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg]))) ((ho.radialDiv (deltaRadialRadial_mem ho hb hm hh hH) 1).mono_exponent
      (show H + 9 / 10 - 2 * κ ≤ (H + 2) - κ by linarith [ho.kappa_nonneg]))) ((ho.dz (deltaAxialRadial_mem ho hb hm hh hH)).mono_exponent
      (show H + 9 / 10 - 2 * κ ≤ (H + 1) + 1 by linarith [ho.kappa_nonneg]))).add ((ho.inv_mul (radialAngularRemainder_mem ho hm hh hH)).mono_exponent
      (show H + 9 / 10 - 2 * κ ≤ H + 9 / 10 by linarith [ho.kappa_nonneg]))).add ((ho.viscosity hh.radial 1).mono_exponent
      (show H + 9 / 10 - 2 * κ ≤ (H + 1) + 1 - 2 * κ by linarith))

include ho hb hm hh hH in
theorem thetaRemainder_mem : MeanClass s (H + 1 - 2 * κ) (thetaRemainder o b m h) := Class.sub ((((ho.slowTime hh.angular).mono_exponent
      (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])).add ((ho.radialDiv (deltaThetaRadial_mem ho hb hm hh hH) 2).mono_exponent
      (show H + 1 - 2 * κ ≤ (H + 1) - κ by linarith [ho.kappa_nonneg]))).add ((ho.dz (deltaThetaAxial_mem ho hb hm hh hH)).mono_exponent
      (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg]))) (ho.viscosity hh.angular 1)

include ho hb hm hh hH in
theorem axialRemainder_mem {δp : Field D} (hp : MeanClass s H δp) :
    MeanClass s (H + 1 - 2 * κ) (axialRemainder o b m h δp) := Class.sub ((((ho.slowTime hh.axial).mono_exponent
      (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg])).add ((ho.radialDiv (deltaAxialRadial_mem ho hb hm hh hH) 1).mono_exponent
      (show H + 1 - 2 * κ ≤ (H + 1) - κ by linarith [ho.kappa_nonneg]))).add ((ho.dz ((deltaAxialAxial_mem ho hb hm hh hH).add hp)).mono_exponent
      (show H + 1 - 2 * κ ≤ H + 1 by linarith [ho.kappa_nonneg]))) (ho.viscosity hh.axial 0)

end Bounds

structure SmoothTriple (U : Set D) (b : Triple D) : Prop where
  radial : SmoothOn U b.radial
  angular : SmoothOn U b.angular
  axial : SmoothOn U b.axial

theorem BaseBounds.smooth {s} {b : Triple D} (h : BaseBounds s b) :
    SmoothTriple s.domain b := ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

theorem CumulativeBounds.smooth {s} {b : Triple D}
    (h : CumulativeBounds s b) : SmoothTriple s.domain b :=
  ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

theorem IncrementBounds.smooth {s} {H} {b : Triple D}
    (h : IncrementBounds s H b) : SmoothTriple s.domain b :=
  ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩

namespace SmoothTriple
variable {U : Set D} {b m h : Triple D}

theorem thetaRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (thetaRadial b m) :=
  ((hb.radial.mul hm.angular).add (hm.radial.mul hb.angular)).add
    (hm.radial.mul hm.angular)

theorem thetaAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (thetaAxial b m) :=
  ((hb.axial.mul hm.angular).add (hb.angular.mul hm.axial)).add
    (hm.axial.mul hm.angular)

theorem axialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (axialRadial b m) :=
  ((hb.radial.mul hm.axial).add (hm.radial.mul hb.axial)).add
    (hm.radial.mul hm.axial)

theorem axialAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (axialAxial b m) :=
  ((hb.axial.mul hm.axial).smul 2).add (hm.axial.mul hm.axial)

theorem radialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m) :
    SmoothOn U (radialRadial b m) :=
  ((hb.radial.mul hm.radial).smul 2).add (hm.radial.mul hm.radial)

theorem deltaThetaRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaThetaRadial b m h) :=
  ((((hb.radial.mul hh.angular).add (hh.radial.mul hb.angular)).add
    (hm.radial.mul hh.angular)).add (hh.radial.mul hm.angular)).add
      (hh.radial.mul hh.angular)

theorem deltaThetaAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaThetaAxial b m h) :=
  ((((hb.axial.mul hh.angular).add (hb.angular.mul hh.axial)).add
    (hm.axial.mul hh.angular)).add (hh.axial.mul hm.angular)).add
      (hh.axial.mul hh.angular)

theorem deltaAxialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaAxialRadial b m h) :=
  ((((hb.radial.mul hh.axial).add (hh.radial.mul hb.axial)).add
    (hm.radial.mul hh.axial)).add (hh.radial.mul hm.axial)).add
      (hh.radial.mul hh.axial)

theorem deltaAxialAxial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaAxialAxial b m h) :=
  (((hb.axial.mul hh.axial).smul 2).add ((hm.axial.mul hh.axial).smul 2)).add
    (hh.axial.mul hh.axial)

theorem deltaRadialRadial (hb : SmoothTriple U b) (hm : SmoothTriple U m)
    (hh : SmoothTriple U h) : SmoothOn U (deltaRadialRadial b m h) :=
  (((hb.radial.mul hh.radial).smul 2).add ((hm.radial.mul hh.radial).smul 2)).add
    (hh.radial.mul hh.radial)

end SmoothTriple

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem thetaAxial_updated (b m h : Triple D) :
    thetaAxial b (updated m h) = thetaAxial b m + deltaThetaAxial b m h := by
  ext n x
  simp [thetaAxial, updated, deltaThetaAxial, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem axialRadial_updated (b m h : Triple D) :
    axialRadial b (updated m h) = axialRadial b m + deltaAxialRadial b m h := by
  ext n x
  simp [axialRadial, updated, deltaAxialRadial, Pi.add_apply, Pi.mul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem axialAxial_updated (b m h : Triple D) :
    axialAxial b (updated m h) = axialAxial b m + deltaAxialAxial b m h := by
  ext n x
  simp [axialAxial, updated, deltaAxialAxial, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem radialRadial_updated (b m h : Triple D) :
    radialRadial b (updated m h) = radialRadial b m + deltaRadialRadial b m h := by
  ext n x
  simp [radialRadial, updated, deltaRadialRadial, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply]
  ring

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem radialAngular_updated (b m h : Triple D) :
    radialAngular b (updated m h) = radialAngular b m +
      (2 : ℝ) • (b.angular * h.angular) + radialAngularRemainder m h := by
  ext n x
  simp [radialAngular, updated, radialAngularRemainder, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply]
  ring

section ExactChanges
variable {U : Set D} (hU : IsOpen U) (o : Operators D)
  (ha : ContDiffOn ℝ ∞ o.radialProfile U) {b m h : Triple D}
  (hb : SmoothTriple U b) (hm : SmoothTriple U m) (hh : SmoothTriple U h)
  (W : Fin 3 → Fin 3 → Field D) (hW : ∀ i j, SmoothOn U (W i j))

include hU ha hb hm hh hW in
theorem thetaResidual_change T :
    Agree U (thetaResidual o b (updated m h) W T - thetaResidual o b m W T)
      (o.fastTime h.angular + thetaRemainder o b m h) := by
  intro n x hx
  simp [thetaResidual, Pi.sub_apply, Pi.add_apply]
  rw [(show thetaRadial b (updated m h) + W 0 1 =
      (thetaRadial b m + W 0 1) + deltaThetaRadial b m h by
      rw [(fun (b m h : Triple D) ↦ show thetaRadial b (updated m h) = thetaRadial b m + deltaThetaRadial b m h by
          ext n x
          simp [thetaRadial, updated, deltaThetaRadial, Pi.add_apply, Pi.mul_apply]
          ring)]; abel), (show thetaAxial b (updated m h) + W 2 1 =
      (thetaAxial b m + W 2 1) + deltaThetaAxial b m h by rw [thetaAxial_updated]; abel)]
  simp [updated]
  rw [o.time_add hU hm.angular hh.angular n hx,
    o.radialDiv_add hU 2 ((hb.thetaRadial hm).add (hW 0 1))
      (hb.deltaThetaRadial hm hh) n hx,
    o.dz_add hU ((hb.thetaAxial hm).add (hW 2 1)) (hb.deltaThetaAxial hm hh) n hx,
    o.viscosity_add hU ha 1 hm.angular hh.angular n hx]
  simp [thetaRemainder, Operators.time, Pi.add_apply, Pi.sub_apply]
  ring

include hU ha hb hm hh hW in
theorem axialResidual_change p δp T (hp : SmoothOn U p)
    (hδp : SmoothOn U δp) :
    Agree U (axialResidual o b (updated m h) W (p + δp) T - axialResidual o b m W p T)
      (o.fastTime h.axial + axialRemainder o b m h δp) := by
  intro n x hx
  simp [axialResidual, Pi.sub_apply, Pi.add_apply]
  rw [(show axialRadial b (updated m h) + W 0 2 =
      (axialRadial b m + W 0 2) + deltaAxialRadial b m h by rw [axialRadial_updated]; abel), (show axialAxial b (updated m h) + W 2 2 + (p + δp) =
      (axialAxial b m + W 2 2 + p) + (deltaAxialAxial b m h + δp) by rw [axialAxial_updated]; abel)]
  simp [updated]
  rw [o.time_add hU hm.axial hh.axial n hx,
    o.radialDiv_add hU 1 ((hb.axialRadial hm).add (hW 0 2))
      (hb.deltaAxialRadial hm hh) n hx,
    o.dz_add hU (((hb.axialAxial hm).add (hW 2 2)).add hp)
      ((hb.deltaAxialAxial hm hh).add hδp) n hx,
    o.viscosity_add hU ha 0 hm.axial hh.axial n hx]
  simp [axialRemainder, Operators.time, Pi.add_apply, Pi.sub_apply]
  ring

include hU ha hb hm hh hW in
theorem gr_change :
    Agree U (gr o b (updated m h) W - gr o b m W)
      (leadingRadial o b h + radialRemainder o b m h) := by
  intro n x hx
  simp [gr, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  rw [(show radialRadial b (updated m h) + W 0 0 =
      (radialRadial b m + W 0 0) + deltaRadialRadial b m h by rw [radialRadial_updated]; abel), (show axialRadial b (updated m h) + W 2 0 =
      (axialRadial b m + W 2 0) + deltaAxialRadial b m h by rw [axialRadial_updated]; abel), radialAngular_updated]
  simp [updated]
  rw [o.time_add hU hm.radial hh.radial n hx,
    o.radialDiv_add hU 1 ((hb.radialRadial hm).add (hW 0 0))
      (hb.deltaRadialRadial hm hh) n hx,
    o.dz_add hU ((hb.axialRadial hm).add (hW 2 0)) (hb.deltaAxialRadial hm hh) n hx,
    o.viscosity_add hU ha 1 hm.radial hh.radial n hx]
  simp [leadingRadial, radialRemainder, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end ExactChanges

theorem cumulative_updated {s} {H} {m h : Triple D}
    (hm : CumulativeBounds s m) (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H) :
    CumulativeBounds s (updated m h) :=
  ⟨hm.radial.add (hh.radial.mono_exponent (by linarith)),
    hm.angular.add (hh.angular.mono_exponent hH),
    hm.axial.add (hh.axial.mono_exponent hH)⟩

section ActualBounds
variable {s : StripData D} {o : Operators D} {κ H : ℝ} {b m h : Triple D}
  (ho : OperatorBounds s o κ) (hb : BaseBounds s b) (hm : CumulativeBounds s m)
  (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H)
  (W : Fin 3 → Fin 3 → Field D) (hW : ∀ i j, SmoothOn s.domain (W i j))

include ho hb hm hh hH hW in
theorem thetaResidual_change_sub_fast_mem T :
    MeanClass s (H + 1 - 2 * κ)
      (thetaResidual o b (updated m h) W T - thetaResidual o b m W T -
        o.fastTime h.angular) := by
  apply class_congr (thetaRemainder_mem ho hb hm hh hH)
  intro n x hx
  have he := thetaResidual_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW T n hx
  simp [Pi.sub_apply, Pi.add_apply] at he ⊢
  linarith

include ho hb hm hh hH hW in
theorem axialResidual_change_sub_fast_mem (p δp T : Field D)
    (hp : SmoothOn s.domain p) (hδp : MeanClass s H δp) :
    MeanClass s (H + 1 - 2 * κ)
      (axialResidual o b (updated m h) W (p + δp) T - axialResidual o b m W p T -
        o.fastTime h.axial) := by
  apply class_congr (axialRemainder_mem ho hb hm hh hH hδp)
  intro n x hx
  have he := axialResidual_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW p δp T hp hδp.smooth n hx
  simp [Pi.sub_apply, Pi.add_apply] at he ⊢
  linarith

include ho hb hm hh hH hW in
/-- The actual radial source change retains the leading centrifugal term. -/
theorem gr_change_sub_leading_mem :
    MeanClass s (H + 9 / 10 - 2 * κ)
      (gr o b (updated m h) W - gr o b m W - leadingRadial o b h) := by
  apply class_congr (radialRemainder_mem ho hb hm hh hH)
  intro n x hx
  have he := gr_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW n hx
  simp [Pi.sub_apply, Pi.add_apply] at he ⊢
  linarith

include ho hb hm hh hH hW in
theorem gr_change_mem (hκ : 2 * κ ≤ 9 / 10) :
    MeanClass s H (gr o b (updated m h) W - gr o b m W) := by
  apply class_congr ((leadingRadial_mem ho hb hh).add
    ((radialRemainder_mem ho hb hm hh hH).mono_exponent (by linarith)))
  exact gr_change s.isOpen_domain o (ho.radialProfile.smooth 0)
    hb.smooth hm.smooth hh.smooth W hW

include ho hb hm hh hH hW in
theorem thetaResidual_change_slow_mem T
    (hslow : ∀ n x, x ∈ s.domain → fderiv ℝ (h.angular n) x o.vT = 0) :
    MeanClass s (H + 1 - 2 * κ)
      (thetaResidual o b (updated m h) W T - thetaResidual o b m W T) := by
  apply class_congr (thetaResidual_change_sub_fast_mem ho hb hm hh hH W hW T)
  intro n x hx
  simp [Pi.sub_apply, Operators.fastTime, hslow n x hx, mul_zero, sub_zero]

include ho hb hm hh hH hW in
theorem axialResidual_change_slow_mem (p δp T : Field D)
    (hp : SmoothOn s.domain p) (hδp : MeanClass s H δp)
    (hslow : ∀ n x, x ∈ s.domain → fderiv ℝ (h.axial n) x o.vT = 0) :
    MeanClass s (H + 1 - 2 * κ)
      (axialResidual o b (updated m h) W (p + δp) T - axialResidual o b m W p T) := by
  apply class_congr (axialResidual_change_sub_fast_mem ho hb hm hh hH W hW p δp T hp hδp)
  intro n x hx
  simp [Pi.sub_apply, Operators.fastTime, hslow n x hx, mul_zero, sub_zero]

end ActualBounds

/-- Independence along an actual affine line removes its Fréchet derivative. -/
theorem directional_zero_of_line_const {f : D → ℝ} {x v}
    (hf : DifferentiableAt ℝ f x) (hline : ∀ t : ℝ, f (x + t • v) = f x) :
    fderiv ℝ f x v = 0 := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    apply hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    · simpa [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    · simp
  rw [(funext hline : (fun t => f (x + t • v)) = fun _ => f x)] at hd
  exact hd.unique (hasDerivAt_const 0 (f x))

section PressureReconstruction

open MeasureTheory Function WeightedRadialPrimitive
open scoped Interval

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The density in (33) is the actual normalized bump, not an assumed
flat multiplier. -/
theorem rho_meanClass
    {a b cL cR} ha hab hcL hcR
    ε S hε hεone
    hS :
    MeanClass (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) 0
      (fun _ (x : ℝ × P) => PressureStream.rho a b hab x.1) := by
  apply (fun {a b cL cR l r : ℝ} ha (hal : a < l) (hrb : r < b)
      hcL hcR
      (ε S : ℕ → ℝ) hε hεone
      hS χ (hχ : ContDiff ℝ ∞ χ)
      (hs : support χ ⊆ Icc l r) ↦ show MeanClass (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) 0
        (fun _ x => χ x.1) by
      obtain ⟨d, hd, hA⟩ := IsCompact.exists_forall_le' isCompact_Icc
        ((zeta_continuous hcL hcR (logLength a b)).comp_continuousOn ((continuousOn_id.div_const a).log (fun x hx =>
            (div_pos (ha.trans (hal.trans_le hx.1)) ha).ne') : ContinuousOn (fun x => logPosition a x) (Icc l r)))
        (fun x hx => zeta_pos cL cR
          (logPosition_mem ha ⟨hal.trans_le hx.1, hx.2.trans_lt hrb⟩))
      refine ⟨fun _ x hx => (zeta_pos cL cR (logPosition_mem ha hx)).le,
        fun _ => (hχ.comp contDiff_fst).contDiffOn, ?_⟩
      intro m
      obtain ⟨B, hB, hC⟩ := cutoff_finiteJet_bound (E := P) a b χ hχ m
      refine ⟨B / d, div_nonneg hB hd.le, 0, ?_⟩
      intro n x hx j hj
      rw [logStrip_majorant_eq ha hcL hcR ε S hε hεone hS 0 (B / d) 0 n x hx]
      simp [Real.rpow_zero, pow_zero, mul_one, logWeight, weight, div_one]
      by_cases hm : x.1 ∈ Icc l r
      · calc
            _ ≤ B := hC j hj x ⟨hx.1.le, hx.2.le⟩
            _ = (B / d) * d := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (hA x.1 hm) (div_nonneg hB hd.le)
      · have hz : iteratedFDeriv ℝ j (fun x => χ x.1) x = 0 := by
            by_contra hn
            exact hm ((TransportPrimitive.iteratedFDeriv_supported (fun _ hx => hs hx : RadialAlias.RadiallySupported l r (fun x => χ x.1)) j) hn)
        rw [hz, norm_zero]
        exact mul_nonneg (div_nonneg hB hd.le) (zeta_pos cL cR (logPosition_mem ha hx)).le) ha (show a < (3 * a + b) / 4 by linarith)
    (show (a + 3 * b) / 4 < b by linarith) hcL hcR ε S hε hεone hS
    _ (PressureStream.rho_contDiff a b hab)
  intro x hx
  rw [PressureStream.rho, ContDiffBump.support_normed_eq] at hx
  change dist x ((a + b) / 2) < (b - a) / 4 at hx
  rw [Real.dist_eq, abs_lt] at hx
  constructor <;> linarith [hx.1, hx.2]

theorem pressureMass_sub {a b} {f g : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : RadialAlias.RadiallySupported a b f)
    (hsg : RadialAlias.RadiallySupported a b g) :
    PressureStream.pressureMass (fun x => f x - g x) =
      fun p => PressureStream.pressureMass f p - PressureStream.pressureMass g p := by
  funext p
  simp [PressureStream.pressureMass, PressureStream.torusAverage_sub hf.continuous hg.continuous]
  exact integral_sub (PressureStream.torusAverage_slice_integrable hf hsf p)
    (PressureStream.torusAverage_slice_integrable hg hsg p)

theorem pressureSource_sub {a b} hab {f g : PressureStream.Lift P → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : RadialAlias.RadiallySupported a b f)
    (hsg : RadialAlias.RadiallySupported a b g) :
    PressureStream.pressureSource a b hab (fun x => f x - g x) =
      fun x => PressureStream.pressureSource a b hab f x -
        PressureStream.pressureSource a b hab g x := by
  funext x
  simp [PressureStream.pressureSource, pressureMass_sub hf hg hsf hsg]
  ring

theorem physicalCompact_sub {a b d} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {f g : ℝ × P → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : RadialAlias.RadiallySupported a b f)
    (hsg : RadialAlias.RadiallySupported a b g) M v :
    RadialPullback.physicalCompact d a b M v (fun x => f x - g x) =
      fun x => RadialPullback.physicalCompact d a b M v f x -
        RadialPullback.physicalCompact d a b M v g x := by
  funext x
  simp only [RadialPullback.physicalCompact, RadialPullback.pullback, comp_apply, (show RadialPullback.normalizeSource d a (fun x => f x - g x) =
      fun x => RadialPullback.normalizeSource d a f x - RadialPullback.normalizeSource d a g x by
      funext x
      simp only [RadialPullback.normalizeSource, smul_sub])]
  exact (fun {a b M : ℝ} {v : P} {f g : ℝ × P → ℝ}
      (hf : Continuous f) (hg : Continuous g)
      (hsf : RadialAlias.RadiallySupported a b f)
      (hsg : RadialAlias.RadiallySupported a b g) χ z ↦ show TransportPrimitive.compactIntegral χ M v (fun x => f x - g x) z =
        TransportPrimitive.compactIntegral χ M v f z -
          TransportPrimitive.compactIntegral χ M v g z by
      have hp : TransportPrimitive.pastIntegral M v (fun x => f x - g x) z =
          TransportPrimitive.pastIntegral M v f z - TransportPrimitive.pastIntegral M v g z :=
        integral_sub (TransportPrimitive.shifted_integrable hf hsf z).integrableOn
          (TransportPrimitive.shifted_integrable hg hsg z).integrableOn
      have ht : TransportPrimitive.totalIntegral M v (fun x => f x - g x) z =
          TransportPrimitive.totalIntegral M v f z - TransportPrimitive.totalIntegral M v g z :=
        integral_sub (TransportPrimitive.shifted_integrable hf hsf z)
          (TransportPrimitive.shifted_integrable hg hsg z)
      simp only [TransportPrimitive.compactIntegral, hp, ht, smul_sub]
      abel) (RadialPullback.normalizeSource_contDiff ha hd hf).continuous
    (RadialPullback.normalizeSource_contDiff ha hd hg).continuous
    (RadialPullback.normalizeSource_supported ha hab hd hsf)
    (RadialPullback.normalizeSource_supported ha hab hd hsg) _ _

/-- Recomputing (33) after an update is exactly applying its linear integral
operator to the actual radial source difference. -/
theorem meanPressure_sub {a b d} (ha : 0 < a) hab (hd : 0 < d)
    {f g : PressureStream.Lift P → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : RadialAlias.RadiallySupported a b f)
    (hsg : RadialAlias.RadiallySupported a b g) M v :
    PressureStream.meanPressure d a b M hab v (fun x => f x - g x) =
      fun x => PressureStream.meanPressure d a b M hab v f x -
        PressureStream.meanPressure d a b M hab v g x := by simp_all [PressureStream.meanPressure, pressureSource_sub hab hf hg hsf hsg, pressureSource_sub, physicalCompact_sub, PressureStream.pressureSource_contDiff, PressureStream.pressureSource_supported]

section ReconstructedTangential

variable {a b d cL cR : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
  (hcL : 0 < cL) (hcR : 0 < cR)
  (ε S : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1)
  (hS : ∀ n, 1 ≤ S n) {κ H : ℝ}
  {o : Operators (PressureStream.Lift P)} {base mean inc : Triple (PressureStream.Lift P)}
  (ho : OperatorBounds (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) o κ)
  (hb : BaseBounds (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) base)
  (hm : CumulativeBounds (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) mean)
  (hh : IncrementBounds (logStripData a b cL cR ha hcL hcR ε S hε hεone hS) H inc)
  (hH : 9 / 10 ≤ H) (hκ : 2 * κ ≤ 9 / 10)
  (W : Fin 3 → Fin 3 → Field (PressureStream.Lift P))
  (hW : ∀ i j, SmoothOn (logStripData a b cL cR ha hcL hcR ε S hε hεone hS).domain (W i j))
  (hf : ∀ n, ContDiff ℝ ∞ (gr o base (updated mean inc) W n))
  (hg : ∀ n, ContDiff ℝ ∞ (gr o base mean W n))
  (hsf : ∀ n, RadialAlias.RadiallySupported a b (gr o base (updated mean inc) W n))
  (hsg : ∀ n, RadialAlias.RadiallySupported a b (gr o base mean W n))

end ReconstructedTangential

end PressureReconstruction

section PhysicalIdentification

open ProblemStatement

private noncomputable def physicalField (f : MeanResidual.Scalar) : Field SpaceTime := fun _ => f

private noncomputable def physicalTriple (b : MeanResidual.Components) : Triple SpaceTime :=
  ⟨physicalField (b 0), physicalField (b 1), physicalField (b 2)⟩

private noncomputable def physicalCovariance (w : MeanResidual.Components) :
    Fin 3 → Fin 3 → Field SpaceTime := fun i j => physicalField (MeanResidual.covariance w i j)

private theorem physical_thetaRadial b m w :
    thetaRadial (physicalTriple b) (physicalTriple m) + physicalCovariance w 0 1 =
      physicalField (MeanResidual.fluxDifference b m w 0 1) := by aesop

private theorem physical_thetaAxial b m w :
    thetaAxial (physicalTriple b) (physicalTriple m) + physicalCovariance w 2 1 =
      physicalField (MeanResidual.fluxDifference b m w 2 1) := by
  ext n q
  simp [thetaAxial, physicalTriple, physicalField, physicalCovariance,
    MeanResidual.fluxDifference, Pi.add_apply, Pi.mul_apply]
  ring

private theorem physical_axialRadial b m w :
    axialRadial (physicalTriple b) (physicalTriple m) + physicalCovariance w 0 2 =
      physicalField (MeanResidual.fluxDifference b m w 0 2) := by aesop

private theorem physical_axialAxial b m w :
    axialAxial (physicalTriple b) (physicalTriple m) + physicalCovariance w 2 2 =
      physicalField (MeanResidual.fluxDifference b m w 2 2) := by
  ext n q
  simp [axialAxial, physicalTriple, physicalField, physicalCovariance,
    MeanResidual.fluxDifference, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem physical_radialRadial b m w :
    radialRadial (physicalTriple b) (physicalTriple m) + physicalCovariance w 0 0 =
      physicalField (MeanResidual.fluxDifference b m w 0 0) := by
  ext n q
  simp [radialRadial, physicalTriple, physicalField, physicalCovariance,
    MeanResidual.fluxDifference, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem physical_radialAxial b m w :
    axialRadial (physicalTriple b) (physicalTriple m) + physicalCovariance w 2 0 =
      physicalField (MeanResidual.fluxDifference b m w 2 0) := by
  ext n q
  simp [axialRadial, physicalTriple, physicalField, physicalCovariance,
    MeanResidual.fluxDifference, Pi.add_apply, Pi.mul_apply]
  ring

private theorem physical_radialAngular b m w :
    radialAngular (physicalTriple b) (physicalTriple m) + physicalCovariance w 1 1 =
      physicalField (MeanResidual.fluxDifference b m w 1 1) := by
  ext n q
  simp [radialAngular, physicalTriple, physicalField, physicalCovariance,
    MeanResidual.fluxDifference, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

end PhysicalIdentification

end NavierStokes.MeanIncrementBounds
