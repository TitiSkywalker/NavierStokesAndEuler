module

public import NavierStokes.SignedCopyBounds
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Function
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
public import Init.SizeOf
public import Init.Tactics
public import NavierStokes.ParticularWaveBounds
open Real

@[expose] public section

/-!
# Joint native-copy bounds for the actual particular inverse

The modal input bounds below quantify their constants before the lattice
copy.  The velocity is the actual finite-path Volterra solve and pressure
is its actual projected pressure coefficient.  No output jet estimate is
assumed, and no assertion that separate copy classes have uniform constants
is used.
-/

noncomputable section

namespace NavierStokes.ParticularCopyBounds

open Set Function Filter WeightedClasses PeriodizedWaveBounds
open CommonCoverSolve TorusInverse ParticularWaveBounds PrimaryODE
open PrimaryPulseBounds
open scoped Topology ContDiff InnerProductSpace


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Primitive modal bounds on neighborhoods of the native support cells.
Every quantitative constant precedes the band and lattice copy. -/
structure ModalControl (s : StripData (P × Plane)) (α : ℝ)
    (d : ℕ → FrameData (P × ℝ)) (t : ℕ → TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : ℕ → Geometry) (L : ℕ → ℝ) (envelope : ℕ → ℝ → ℝ)
    (cells : ℕ → Frequency → Set (P × Plane)) where
  neighborhood : ℕ → Frequency → Set (P × Plane)
  open_neighborhood : ∀ n k, IsOpen (neighborhood n k)
  contains : ∀ n k x, x ∈ s.domain → x ∈ cells n k → x ∈ neighborhood n k
  interval : ℕ → Set ℝ
  open_interval : ∀ n, IsOpen (interval n)
  length_pos : ∀ n, 0 < L n
  contains_interval : ∀ n, Icc 0 (L n) ⊆ interval n
  bridge : ∀ n k, PrimaryCopyBridge.Inputs (d n) (t n) harmonic (g n) k (neighborhood n k) 0 (L n)
  coefficient_smooth : ∀ n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic) (neighborhood n k ×ˢ interval n)
  forcing_smooth : ∀ n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
      (PrimaryCopyBridge.copySource (t n).source (g n) k)) (neighborhood n k ×ˢ interval n)
  columns_smooth : ∀ n k (i : Fin 2), ContDiffOn ℝ ∞
    (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i) (neighborhood n k ×ˢ interval n)
  current_slot : ∀ n k x, x ∈ neighborhood n k → ((g n).coordinates k x.2).2 ∈ Ioo 0 (L n)
  rate : ℕ → ℝ → ℝ
  envelope_pos : ∀ n v, 0 < envelope n v
  envelope_deriv : ∀ n v, HasDerivAt (envelope n) (rate n v * envelope n v) v
  errorRate : ℕ → ℝ
  errorRate_nonneg : ∀ n, 0 ≤ errorRate n
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  coordinate_power : ℕ
  length_bound : ∀ n, L n ≤ constant * s.slow n
  exponential_bound : ∀ n, exp (errorRate n * L n) ≤ constant
  coordinate_bound : ∀ n, CommonCoverClass.argumentCost (g n) ≤ constant * s.slow n ^ coordinate_power
  energy : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ∀ v ∈ Icc 0 (L n), ∀ z,
    ⟪z, (PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic (x,v) z⟫_ℝ ≤
      (rate n v + errorRate n) * ‖z‖^2
  input_jets : ∀ N, ∃ C, 0 ≤ C ∧ ∃ m,
    ∀ n k x, x ∈ s.domain → x ∈ cells n k → ∀ j ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic) (x,v)‖ ≤
        C * s.growth n x ^ m ∧
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
        (PrimaryCopyBridge.copySource (t n).source (g n) k)) (x,v)‖ ≤
        (s.epsilon n ^ α * sqrt (s.zeta x)) * C * s.growth n x ^ m * envelope n v ∧
      ∀ i, ‖iteratedFDeriv ℝ j
        (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i) (x,v)‖ ≤ C * s.growth n x ^ m

namespace ModalControl

variable {s : StripData (P × Plane)} {α : ℝ}
  {d : ℕ → FrameData (P × ℝ)} {t : ℕ → TangentData P ProblemStatement.Space}
  {harmonic : ℤ} {g : ℕ → Geometry} {L : ℕ → ℝ} {envelope : ℕ → ℝ → ℝ}
  {cells : ℕ → Frequency → Set (P × Plane)}
  (h : ModalControl s α d t harmonic g L envelope cells)

include h

theorem smooth_at (hL : ∀ n, 0 < L n) {n} {k} {x}
    (hx : x ∈ s.domain) (hk : x ∈ cells n k) :
    ContDiffAt ℝ ∞ ((t n).linearData.copySolve (g n) (hL n).le k) x :=
  (copySolve_contDiffOn_from_modal (d n) (t n) harmonic (g n) k (hL n)
    (h.open_neighborhood n k) (h.open_interval n) (h.contains_interval n) (h.bridge n k)
    (h.coefficient_smooth n k) (h.forcing_smooth n k) (h.columns_smooth n k)
    (h.current_slot n k)).contDiffAt ((h.open_neighborhood n k).mem_nhds (h.contains n k x hx hk))

/-- The actual finite-path solve has one bound for all lattice copies.
The comparison keeps the native Gaussian envelope in the output weight. -/
theorem localJets (hL : ∀ n, 0 < L n) (W : ℕ → P × Plane → ℝ)
    (hW : ∀ n k x, x ∈ s.domain → x ∈ cells n k → envelope n ((g n).coordinates k x.2).2 ≤ W n x) :
    LocalJets s (fun n x => sqrt (s.zeta x) * W n x) α cells
      (fun n k => (t n).linearData.copySolve (g n) (hL n).le k) := by
  refine ⟨fun _ _ _ hx hk => h.smooth_at hL hx hk, ?_⟩
  intro N
  obtain ⟨C, hC, m, hm⟩ := h.input_jets N
  let K := C + h.constant + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith [h.constant_ge_one]
  have hCK : C ≤ K := by dsimp [K]; linarith [h.constant_ge_one]
  have hD : h.constant ≤ K := by dsimp [K]; linarith
  let B := (2 : ℝ) ^ (N + 1) * rescaleConstant N K ^ 3
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (hK.trans (le_rescaleConstant N K)))
  have hE : 0 ≤ ambientJetConstant N := by unfold ambientJetConstant; positivity
  have hK₀ : 0 ≤ h.constant := zero_le_one.trans h.constant_ge_one
  refine ⟨ambientJetConstant N * B ^ (N + 1) * K * h.constant ^ N,
    by positivity, (m + 2) * (N + 1) + m + h.coordinate_power * N, ?_⟩
  intro n k p hp hA j hj
  have hG := s.one_le_growth n p
  have hG0 := s.growth_nonneg n p
  have hw : 0 ≤ s.epsilon n ^ α * sqrt (s.zeta p) :=
    mul_nonneg (rpow_pos_of_pos (s.epsilon_pos n) α).le (sqrt_nonneg _)
  apply (copySolve_jet_bound_from_modal (d n) (t n) harmonic (g n) k (hL n) hG hK
      (h.errorRate_nonneg n) hw
      ((h.length_bound n).trans (mul_le_mul hD (s.slow_le_growth n p)
        (zero_le_one.trans (s.one_le_slow n)) (zero_le_one.trans hK)))
      ((h.exponential_bound n).trans hD) (h.neighborhood n k) (h.interval n)
      (h.open_neighborhood n k) (h.open_interval n) (h.contains_interval n) (h.bridge n k)
      (h.coefficient_smooth n k) (h.forcing_smooth n k) (h.columns_smooth n k)
      (envelope n) (h.rate n) (h.envelope_pos n) (h.envelope_deriv n) (h.contains n k p hp hA)
      (h.current_slot n k p (h.contains n k p hp hA)) (h.energy n k p hp hA)
      m N (show ∀ i ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ i ((PrimaryCopyBridge.copyFrame (d n) (g n) k).coefficient harmonic)
        (p,v)‖ ≤ K * s.growth n p ^ m by
          intro i hi v hv
          exact (hm n k p hp hA i hi v hv).1.trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hG0 _))) (show ∀ i ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ i ((PrimaryCopyBridge.copyFrame (d n) (g n) k).forcing
        (PrimaryCopyBridge.copySource (t n).source (g n) k)) (p,v)‖ ≤
        (s.epsilon n ^ α * sqrt (s.zeta p)) * K * s.growth n p ^ m * envelope n v by
          intro i hi v hv
          exact (hm n k p hp hA i hi v hv).2.1.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCK hw) (pow_nonneg hG0 _)) (h.envelope_pos n v).le)) (show ∀ i, ∀ q ≤ N, ∀ v ∈ Icc 0 (L n),
      ‖iteratedFDeriv ℝ q (synthesisColumn (PrimaryCopyBridge.copyFrame (d n) (g n) k) i)
        (p,v)‖ ≤ K * s.growth n p ^ m by
                  intro i q hq v hv
                  exact (hm n k p hp hA q hq v hv).2.2 i |>.trans
                    (mul_le_mul_of_nonneg_right hCK (pow_nonneg hG0 _))) j hj).trans
  have hen := (h.envelope_pos n ((g n).coordinates k p.2).2).le
  calc
    _ ≤ ambientJetConstant N *
        ((s.epsilon n ^ α * sqrt (s.zeta p)) * B ^ (N + 1) *
          s.growth n p ^ ((m + 2) * (N + 1)) * envelope n ((g n).coordinates k p.2).2) *
        (K * s.growth n p ^ m) * (h.constant ^ N * s.growth n p ^ (h.coordinate_power * N)) := by
      apply mul_le_mul_of_nonneg_left (show CommonCoverClass.argumentCost (g n) ^ j ≤
      h.constant ^ N * s.growth n p ^ (h.coordinate_power * N) by
          calc
            _ ≤ (h.constant * s.growth n p ^ h.coordinate_power) ^ j := pow_le_pow_left₀
              (zero_le_one.trans (CommonCoverClass.one_le_argumentCost (g n))) ((h.coordinate_bound n).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n p) _)
                  (zero_le_one.trans h.constant_ge_one)) : CommonCoverClass.argumentCost (g n) ≤ h.constant * s.growth n p ^ h.coordinate_power) j
            _ ≤ (h.constant * s.growth n p ^ h.coordinate_power) ^ N := pow_le_pow_right₀
              (one_le_mul_of_one_le_of_one_le h.constant_ge_one (one_le_pow₀ hG)) hj
            _ = _ := by rw [mul_pow, pow_mul])
      exact mul_nonneg (mul_nonneg hE (by positivity)) (by positivity)
    _ ≤ ambientJetConstant N *
        ((s.epsilon n ^ α * sqrt (s.zeta p)) * B ^ (N + 1) *
          s.growth n p ^ ((m + 2) * (N + 1)) * W n p) *
        (K * s.growth n p ^ m) * (h.constant ^ N * s.growth n p ^ (h.coordinate_power * N)) := by
      gcongr
      exact hW n k p hp hA
    _ = _ := by unfold majorant; simp; ring

end ModalControl

section Pressure

open SignedCopyBounds

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {cells : ℕ → I → Set D} {w : ℕ → D → ℝ} {α : ℝ}
  {normal normalDot velocity forcing : ℕ → I → D → ProblemStatement.Space}
  {action : ℕ → I → D → ProblemStatement.Space →L[ℝ] ProblemStatement.Space}

/-- The actual forcing contributes its normal projection to pressure. -/
theorem forced_pressureCoefficient
    (hN : LocalJets s (fun _ _ => 1) 0 cells normal)
    (hNd : LocalJets s (fun _ _ => 1) 0 cells normalDot)
    (hA : LocalJets s (fun _ _ => 1) 0 cells action)
    (hu : LocalJets s w α cells velocity) (hf : LocalJets s w α cells forcing)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖normal n k x‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖normal n k x‖ ≤ M) :
    LocalJets s w α cells (fun n k x => TangentProjection.pressureCoefficient
      (normal n k x) (normalDot n k x) (velocity n k x)
      (action n k x (velocity n k x)) (forcing n k x)) := by
  simpa [TangentProjection.pressureCoefficient, real_inner_self_eq_norm_sq,
    div_eq_mul_inv, mul_comm] using (local_coeff_mul (local_normalInverse hN hb hl hh) ((local_sub (local_inner hN (show LocalJets s w α cells (fun n k x => action n k x (velocity n k x)) by
          have he := hA.bilinear hu (ContinuousLinearMap.apply ℝ ProblemStatement.Space).flip
              (fun _ _ _ => zero_le_one) hw
          simp [one_mul, zero_add] at he
          exact he) hw) (local_inner hNd hu hw) hw).add
        (local_inner hN hf hw) hw) hw)

theorem forced_projectedPressure
    (hN : LocalJets s (fun _ _ => 1) 0 cells normal)
    (hNd : LocalJets s (fun _ _ => 1) 0 cells normalDot)
    (hA : LocalJets s (fun _ _ => 1) 0 cells action)
    (hu : LocalJets s w α cells velocity) (hf : LocalJets s w α cells forcing)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    {b M} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖normal n k x‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖normal n k x‖ ≤ M)
    {frequency : ℕ → ℝ} (hfrequency : BandBound s (1/2) (1 / frequency ·)) :
    LocalJets s w (α+1/2) cells (fun n k => projectedPressure (frequency n)
      (normal n k) (normalDot n k) (velocity n k) (fun x => action n k x (velocity n k x))
      (forcing n k)) := by
  apply local_of_eq (local_band_smul ((forced_pressureCoefficient hN hNd hA hu hf hw hb hl hh).map
      (Complex.I • Complex.ofRealCLM)) hfrequency hw)
  intro n k x
  simp [projectedPressure, _root_.smul_apply, Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.real_smul,
    div_eq_mul_inv, mul_comm, mul_one, Complex.ofReal_inv]

end Pressure

section ActualComplex

open HarmonicCalculus LinearWaveBounds

variable {s : StripData (P × Plane)} {α : ℝ}
  (base : WaveCoefficients (P × Plane))
  (t : ℕ → TangentData P ProblemStatement.Space) (source : ℕ → P × Plane → ComplexVector)
  (g : ℕ → Geometry) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
  (envelope : ℕ → ℝ → ℝ) (W : ℕ → P × Plane → ℝ)
  (d : ℕ → FrameData (P × ℝ)) (harmonic : ℤ)
  (cells : ℕ → Frequency → Set (P × Plane))

/-- Native bounds for the literal complex particular velocity and its
forced pressure, with constants preceding every copy selector. -/
theorem coefficients_jets
    (hr : ModalControl s α d (fun n => realData (t n) (source n)) harmonic g L envelope cells)
    (hi : ModalControl s α d (fun n => imagData (t n) (source n)) harmonic g L envelope cells)
    (hW : ∀ n x, x ∈ s.domain → 0 ≤ W n x)
    (hcompare : ∀ n k x, x ∈ s.domain → x ∈ cells n k →
      envelope n ((g n).coordinates k x.2).2 ≤ W n x)
    (hN : LocalJets s (fun _ _ => 1) 0 cells
      (fun n k x => (t n).normal (nativePoint (g n) k x)))
    (hNd : LocalJets s (fun _ _ => 1) 0 cells
      (fun n k x => (t n).normalDot (nativePoint (g n) k x)))
    (hA : LocalJets s (fun _ _ => 1) 0 cells
      (fun n k x => (t n).action (nativePoint (g n) k x)))
    (hf : LocalJets s (fun n x => sqrt (s.zeta x) * W n x) α cells (fun n _ => source n))
    {b M} (hb : 0 < b)
    (hl : ∀ n k x, x ∈ s.domain → x ∈ cells n k → b ≤ ‖(t n).normal (nativePoint (g n) k x)‖)
    (hh : ∀ n k x, x ∈ s.domain → x ∈ cells n k → ‖(t n).normal (nativePoint (g n) k x)‖ ≤ M)
    (hfrequency : BandBound s (1/2) (1 / base.frequency ·)) :
    LocalJets s (fun n x => sqrt (s.zeta x) * W n x) α cells
      (fun n k => (complexCopyCoefficients base t source g (fun _ => k) L hL).amplitude n) ∧
    LocalJets s (fun n x => sqrt (s.zeta x) * W n x) (α+1/2) cells
      (fun n k => (complexCopyCoefficients base t source g (fun _ => k) L hL).pressure n) := by
  have hB n x hx := mul_nonneg (sqrt_nonneg (s.zeta x)) (hW n x hx)
  have hur := hr.localJets hL W hcompare
  have hui := hi.localJets hL W hcompare
  refine ⟨((hur.map CurlClassBounds.complexify).add
      ((hui.map CurlClassBounds.complexify).map (complexScale Complex.I)) hB), ?_⟩
  apply (forced_projectedPressure hN hNd hA hur (hf.map realPart) hB hb hl hh hfrequency).add ((forced_projectedPressure hN hNd hA hui (hf.map imagPart) hB hb hl hh hfrequency).map ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)) hB

end ActualComplex

section NativeEnvelope

end NativeEnvelope

section UniformLabels

variable {Label : Type}

/-- All primitive constants are chosen before the external spatial label
as well as the band and native lattice copy. -/
structure UniformModalControl (s : StripData (P × Plane)) (α : ℝ)
    (d : Label → ℕ → FrameData (P × ℝ))
    (t : Label → ℕ → TangentData P ProblemStatement.Space)
    (harmonic : ℤ) (g : Label → ℕ → Geometry) (L : Label → ℕ → ℝ)
    (envelope : Label → ℕ → ℝ → ℝ) (cells : Label → ℕ → Frequency → Set (P × Plane)) where
  neighborhood : Label → ℕ → Frequency → Set (P × Plane)
  open_neighborhood : ∀ l n k, IsOpen (neighborhood l n k)
  contains : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → x ∈ neighborhood l n k
  interval : Label → ℕ → Set ℝ
  open_interval : ∀ l n, IsOpen (interval l n)
  length_pos : ∀ l n, 0 < L l n
  contains_interval : ∀ l n, Icc 0 (L l n) ⊆ interval l n
  bridge : ∀ l n k, PrimaryCopyBridge.Inputs (d l n) (t l n) harmonic (g l n) k
    (neighborhood l n k) 0 (L l n)
  coefficient_smooth : ∀ l n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic)
      (neighborhood l n k ×ˢ interval l n)
  forcing_smooth : ∀ l n k, ContDiffOn ℝ ∞
    ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).forcing
      (PrimaryCopyBridge.copySource (t l n).source (g l n) k)) (neighborhood l n k ×ˢ interval l n)
  columns_smooth : ∀ l n k (i : Fin 2), ContDiffOn ℝ ∞
    (synthesisColumn (PrimaryCopyBridge.copyFrame (d l n) (g l n) k) i)
      (neighborhood l n k ×ˢ interval l n)
  current_slot : ∀ l n k x, x ∈ neighborhood l n k → ((g l n).coordinates k x.2).2 ∈ Ioo 0 (L l n)
  rate : Label → ℕ → ℝ → ℝ
  envelope_pos : ∀ l n v, 0 < envelope l n v
  envelope_deriv : ∀ l n v, HasDerivAt (envelope l n) (rate l n v * envelope l n v) v
  errorRate : Label → ℕ → ℝ
  errorRate_nonneg : ∀ l n, 0 ≤ errorRate l n
  constant : ℝ
  constant_ge_one : 1 ≤ constant
  coordinate_power : ℕ
  length_bound : ∀ l n, L l n ≤ constant * s.slow n
  exponential_bound : ∀ l n, exp (errorRate l n * L l n) ≤ constant
  coordinate_bound : ∀ l n, CommonCoverClass.argumentCost (g l n) ≤ constant * s.slow n ^ coordinate_power
  energy : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ∀ v ∈ Icc 0 (L l n), ∀ z,
    ⟪z, (PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic (x,v) z⟫_ℝ ≤
      (rate l n v + errorRate l n) * ‖z‖^2
  input_jets : ∀ N, ∃ C, 0 ≤ C ∧ ∃ m,
    ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ∀ j ≤ N, ∀ v ∈ Icc 0 (L l n),
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).coefficient harmonic) (x,v)‖ ≤
        C * s.growth n x ^ m ∧
      ‖iteratedFDeriv ℝ j ((PrimaryCopyBridge.copyFrame (d l n) (g l n) k).forcing
        (PrimaryCopyBridge.copySource (t l n).source (g l n) k)) (x,v)‖ ≤
        (s.epsilon n ^ α * sqrt (s.zeta x)) * C * s.growth n x ^ m * envelope l n v ∧
      ∀ i, ‖iteratedFDeriv ℝ j
        (synthesisColumn (PrimaryCopyBridge.copyFrame (d l n) (g l n) k) i) (x,v)‖ ≤ C * s.growth n x ^ m

namespace UniformModalControl

variable {s : StripData (P × Plane)} {α : ℝ}
  {d : Label → ℕ → FrameData (P × ℝ)}
  {t : Label → ℕ → TangentData P ProblemStatement.Space}
  {harmonic : ℤ} {g : Label → ℕ → Geometry} {L : Label → ℕ → ℝ}
  {envelope : Label → ℕ → ℝ → ℝ} {cells : Label → ℕ → Frequency → Set (P × Plane)}

noncomputable def pull (h : UniformModalControl s α d t harmonic g L envelope cells)
    (e : ℕ → ℕ × Label) :
    ModalControl (UniformPrimaryWeights.reindexedStrip s e) α
      (fun n => d (e n).2 (e n).1) (fun n => t (e n).2 (e n).1) harmonic
      (fun n => g (e n).2 (e n).1) (fun n => L (e n).2 (e n).1)
      (fun n => envelope (e n).2 (e n).1) (fun n => cells (e n).2 (e n).1) where
  neighborhood n := h.neighborhood (e n).2 (e n).1
  open_neighborhood n := h.open_neighborhood (e n).2 (e n).1
  contains n := h.contains (e n).2 (e n).1
  interval n := h.interval (e n).2 (e n).1
  open_interval n := h.open_interval (e n).2 (e n).1
  length_pos n := h.length_pos (e n).2 (e n).1
  contains_interval n := h.contains_interval (e n).2 (e n).1
  bridge n := h.bridge (e n).2 (e n).1
  coefficient_smooth n := h.coefficient_smooth (e n).2 (e n).1
  forcing_smooth n := h.forcing_smooth (e n).2 (e n).1
  columns_smooth n := h.columns_smooth (e n).2 (e n).1
  current_slot n := h.current_slot (e n).2 (e n).1
  rate n := h.rate (e n).2 (e n).1
  envelope_pos n := h.envelope_pos (e n).2 (e n).1
  envelope_deriv n := h.envelope_deriv (e n).2 (e n).1
  errorRate n := h.errorRate (e n).2 (e n).1
  errorRate_nonneg n := h.errorRate_nonneg (e n).2 (e n).1
  constant := h.constant
  constant_ge_one := h.constant_ge_one
  coordinate_power := h.coordinate_power
  length_bound n := h.length_bound (e n).2 (e n).1
  exponential_bound n := h.exponential_bound (e n).2 (e n).1
  coordinate_bound n := h.coordinate_bound (e n).2 (e n).1
  energy n := h.energy (e n).2 (e n).1
  input_jets N := by
    obtain ⟨C, hC, m, hb⟩ := h.input_jets N
    exact ⟨C, hC, m, fun n => hb (e n).2 (e n).1⟩

end UniformModalControl

noncomputable def reindexedBase {D : Type*} (base : Label → LinearWaveBounds.WaveCoefficients D)
    (e : ℕ → ℕ × Label) : LinearWaveBounds.WaveCoefficients D where
  radius n := (base (e n).2).radius (e n).1
  radialBase n := (base (e n).2).radialBase (e n).1
  frequencyBase n := (base (e n).2).frequencyBase (e n).1
  axialBase n := (base (e n).2).axialBase (e n).1
  phase n := (base (e n).2).phase (e n).1
  amplitude n := (base (e n).2).amplitude (e n).1
  pressure n := (base (e n).2).pressure (e n).1
  frequency n := (base (e n).2).frequency (e n).1

open HarmonicCalculus LinearWaveBounds SignedCopyBounds

variable [Countable Label] [Nonempty Label]
  {s : StripData (P × Plane)} {α : ℝ}
  (base : Label → WaveCoefficients (P × Plane))
  (t : Label → ℕ → TangentData P ProblemStatement.Space)
  (source : Label → ℕ → P × Plane → ComplexVector)
  (g : Label → ℕ → Geometry) (L : Label → ℕ → ℝ) (hL : ∀ l n, 0 < L l n)
  (envelope : Label → ℕ → ℝ → ℝ) (W : Label → ℕ → P × Plane → ℝ)
  (d : Label → ℕ → FrameData (P × ℝ)) (harmonic : ℤ)
  (cells : Label → ℕ → Frequency → Set (P × Plane))

/-- Uniformity includes external countable spatial labels without
changing their envelopes or selecting separate output constants. -/
theorem uniform_coefficients_jets
    (hr : UniformModalControl s α d (fun l n => realData (t l n) (source l n)) harmonic g L envelope cells)
    (hi : UniformModalControl s α d (fun l n => imagData (t l n) (source l n)) harmonic g L envelope cells)
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (hcompare : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k →
      envelope l n ((g l n).coordinates k x.2).2 ≤ W l n x)
    (hN : UniformLocalJets s (fun _ _ _ => 1) 0 cells
      (fun l n k x => (t l n).normal (nativePoint (g l n) k x)))
    (hNd : UniformLocalJets s (fun _ _ _ => 1) 0 cells
      (fun l n k x => (t l n).normalDot (nativePoint (g l n) k x)))
    (hA : UniformLocalJets s (fun _ _ _ => 1) 0 cells
      (fun l n k x => (t l n).action (nativePoint (g l n) k x)))
    (hf : UniformLocalJets s (fun l n x => sqrt (s.zeta x) * W l n x) α cells (fun l n _ => source l n))
    {b M} (hb : 0 < b)
    (hl : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → b ≤ ‖(t l n).normal (nativePoint (g l n) k x)‖)
    (hh : ∀ l n k x, x ∈ s.domain → x ∈ cells l n k → ‖(t l n).normal (nativePoint (g l n) k x)‖ ≤ M)
    (hfrequency : UniformPrimaryWeights.UniformBandBound s (1/2) (fun l n => 1 / (base l).frequency n)) :
    UniformLocalJets s (fun l n x => sqrt (s.zeta x) * W l n x) α cells
      (fun l n k => (complexCopyCoefficients (base l) (t l) (source l) (g l) (fun _ => k) (L l) (hL l)).amplitude n) ∧
    UniformLocalJets s (fun l n x => sqrt (s.zeta x) * W l n x) (α+1/2) cells
      (fun l n k => (complexCopyCoefficients (base l) (t l) (source l) (g l) (fun _ => k) (L l) (hL l)).pressure n) := by
  let e := UniformPrimaryWeights.enumeration Label
  have he : Surjective e := UniformPrimaryWeights.enumeration_surjective Label
  have hB := coefficients_jets (reindexedBase base e)
    (fun n => t (e n).2 (e n).1) (fun n => source (e n).2 (e n).1)
    (fun n => g (e n).2 (e n).1) (fun n => L (e n).2 (e n).1) (fun n => hL (e n).2 (e n).1)
    (fun n => envelope (e n).2 (e n).1) (fun n => W (e n).2 (e n).1)
    (fun n => d (e n).2 (e n).1) harmonic (fun n => cells (e n).2 (e n).1)
    (hr.pull e) (hi.pull e) (fun n => hW (e n).2 (e n).1)
    (fun n => hcompare (e n).2 (e n).1) (local_pull hN e) (local_pull hNd e) (local_pull hA e)
    (local_pull hf e) hb (fun n => hl (e n).2 (e n).1) (fun n => hh (e n).2 (e n).1)
    (UniformPrimaryWeights.pull_bandBound hfrequency e)
  exact ⟨uniform_local_of_pull he hB.1, uniform_local_of_pull he hB.2⟩

end UniformLabels

section PeriodicTranslation

open HarmonicCalculus

end PeriodicTranslation

end NavierStokes.ParticularCopyBounds

end
