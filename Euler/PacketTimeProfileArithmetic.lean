module

public import Euler.PacketCylinderWeightedProduct
public import Aesop.BuiltinRules
public import Lean.Meta.Tactic.NormCast
public import Euler.PacketCylinderProfileChange
public import Euler.PacketGradeAbsorption

@[expose] public section

/-! Exact time-profile bookkeeping for the high, mean, and previous-corrector terms. -/

namespace EulerPacketTimeProfile

def meanScale (H : ℝ) (p : ℕ) : ℝ := H^(2*p-2)
def highScale (γ H : ℝ) (p : ℕ) : ℝ := γ*meanScale H p

theorem meanScale_pos H (hH : 0 < H) p : 0 < meanScale H p := pow_pos hH _
theorem highScale_pos γ H (hγ : 0 < γ) (hH : 0 < H) p :
    0 < highScale γ H p := mul_pos hγ (meanScale_pos H hH p)

theorem meanScale_mono H (hH : 1 ≤ H) {i j} (hij : i ≤ j) :
    meanScale H i ≤ meanScale H j :=
  pow_le_pow_right₀ hH (by omega : 2*i-2 ≤ 2*j-2)

theorem highScale_mono γ H (hγ : 0 ≤ γ) (hH : 1 ≤ H) {i j} (hij : i ≤ j) :
    highScale γ H i ≤ highScale γ H j :=
  mul_le_mul_of_nonneg_left (meanScale_mono H hH hij) hγ

theorem meanScale_slow_identity H i j p
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*meanScale H j*H^2 = meanScale H p := by
  simp [meanScale,← pow_add]
  congr 1
  omega

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem slow_mean_mean H (hH : 1 ≤ H) i j p
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*meanScale H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  calc
    _ ≤ (meanScale H i*meanScale H j)*H^2 :=
      le_mul_of_one_le_right (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _)) (show (1 : ℝ) ≤ H^2 by nlinarith)
    _ = _ := meanScale_slow_identity H i j p hi hj hp

theorem slow_high_high_mean γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    highScale γ H i*highScale γ H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  calc
    _ = γ^2*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ H^2*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ hγH 2)
        (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = meanScale H i*meanScale H j*H^2 := by ring
    _ = _ := meanScale_slow_identity H i j p hi hj hp

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem slow_high_high_high γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    highScale γ H i*highScale γ H j ≤ highScale γ H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  calc
    _ = γ^2*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ (γ*H^2)*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right (show γ^2 ≤ γ*H^2 by linarith [mul_nonneg hγ (sub_nonneg.2 (hγH.trans (show H ≤ H^2 by nlinarith)))]) (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = γ*(meanScale H i*meanScale H j*H^2) := by ring
    _ = _ := congrArg (γ * ·) (meanScale_slow_identity H i j p hi hj hp)

theorem slow_mean_high_high γ H (hγ : 0 ≤ γ) (hH : 1 ≤ H)
    i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*highScale γ H j ≤ highScale γ H p := by simp_all [highScale, mul_left_comm, mul_le_mul_of_nonneg_left, slow_mean_mean]

set_option maxHeartbeats 800000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
theorem slow_mean_high_mean γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) :
    meanScale H i*highScale γ H j ≤ meanScale H p := by
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  calc
    _ = γ*(meanScale H i*meanScale H j) := by unfold highScale; ring
    _ ≤ H^2*(meanScale H i*meanScale H j) :=
      mul_le_mul_of_nonneg_right (show γ ≤ H^2 by nlinarith) (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = meanScale H i*meanScale H j*H^2 := by ring
    _ = _ := meanScale_slow_identity H i j p hi hj hp

theorem fast_mean_high γ H i j p
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    meanScale H i*highScale γ H j = highScale γ H p := by
  unfold highScale meanScale
  rw [mul_left_comm,← pow_add]
  congr 1
  congr 1
  omega

theorem fast_corrector_high_mean γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    i j p (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H j ≤ meanScale H p := by grind [slow_high_high_mean]

theorem fast_corrector_high_high γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    i j p (hi : 2 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) :
    highScale γ H (i-1)*highScale γ H j ≤ highScale γ H p := by grind [slow_high_high_high]

theorem previous_linear_mean γ H (hγ : 0 ≤ γ) (hγH : γ ≤ H) (hH : 1 ≤ H)
    p (hp : 2 ≤ p) : highScale γ H (p-1) ≤ meanScale H p := by
  simpa [meanScale,show 2*1-2=0 by omega,pow_zero,one_mul] using (slow_mean_high_mean γ H hγ hγH hH 1 (p-1) p (by omega) (by omega) (by omega))

end EulerPacketTimeProfile

end

-- merged from Euler/PacketTimeProfiles.lean
section
@[expose] public section

/-! The actual continuous time weights for the high and mean packet grades. -/

noncomputable section

namespace EulerPacketTimeProfile

open Set EulerPacketCylinderField

variable (K : Type*) [TopologicalSpace K]

structure Scales where
  growth : C(K,ℝ)
  growth_pos : ∀ t, 0 < growth t
  H0 : ℝ
  H0_one_le : 1 ≤ H0
  growth_le : ∀ t, growth t ≤ H0

namespace Scales

variable {K}

/-- Compactness supplies the single grade-independent upper scale. -/
def ofGrowth [CompactSpace K] (g : C(K,ℝ)) (hg : ∀ t, 0 < g t) : Scales K where
  growth := g
  growth_pos := hg
  H0 := max 1 ‖g‖
  H0_one_le := le_max_left _ _
  growth_le t := (le_trans (le_abs_self (g t))
    (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm t)).trans (le_max_right _ _)

variable (S : Scales K)

def mean (p : ℕ) : C(K,ℝ) := ContinuousMap.const K (meanScale S.H0 p)
def high (p : ℕ) : C(K,ℝ) := S.growth*S.mean p

@[simp] theorem mean_apply p t : S.mean p t = meanScale S.H0 p := rfl
@[simp] theorem high_apply p t : S.high p t = highScale (S.growth t) S.H0 p := rfl

theorem H0_pos : 0 < S.H0 := zero_lt_one.trans_le S.H0_one_le
theorem mean_pos p t : 0 < S.mean p t := meanScale_pos S.H0 S.H0_pos p
theorem high_pos p t : 0 < S.high p t := by simp [highScale_pos, S.growth_pos, S.H0_pos]

theorem high_mono {i j} (hij : i ≤ j) t : S.high i t ≤ S.high j t :=
  highScale_mono (S.growth t) S.H0 (S.growth_pos t).le S.H0_one_le hij

@[simp] theorem high_one t : S.high 1 t = S.growth t := by simp [high_apply, highScale, meanScale, pow_zero, mul_one]

theorem slow_mean_mean_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) t :
    S.mean i t*S.mean j t ≤ S.mean p t := slow_mean_mean S.H0 S.H0_one_le i j p hi hj hp

theorem slow_high_high_mean_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) t :
    S.high i t*S.high j t ≤ S.mean p t :=
  slow_high_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_high_high_high_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) t :
    S.high i t*S.high j t ≤ S.high p t :=
  slow_high_high_high (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_mean_high_mean_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) t :
    S.mean i t*S.high j t ≤ S.mean p t :=
  slow_mean_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le i j p hi hj hp

theorem slow_mean_high_high_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p) t :
    S.mean i t*S.high j t ≤ S.high p t :=
  slow_mean_high_high (S.growth t) S.H0 (S.growth_pos t).le S.H0_one_le i j p hi hj hp

theorem fast_mean_high_bound i j p (hi : 1 ≤ i) (hj : 1 ≤ j) (hp : i+j=p+1) t :
    S.mean i t*S.high j t = S.high p t :=
  fast_mean_high (S.growth t) S.H0 i j p hi hj hp

theorem fast_corrector_high_mean_bound i j p (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hp : i+j=p+1) t : S.high (i-1) t*S.high j t ≤ S.mean p t :=
  fast_corrector_high_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem fast_corrector_high_high_bound i j p (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hp : i+j=p+1) t : S.high (i-1) t*S.high j t ≤ S.high p t :=
  fast_corrector_high_high (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
    S.H0_one_le i j p hi hj hp

theorem previous_linear_mean_bound p (hp : 2 ≤ p) t : S.high (p-1) t ≤ S.mean p t :=
  previous_linear_mean (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t) S.H0_one_le p hp

end Scales
end EulerPacketTimeProfile

end
