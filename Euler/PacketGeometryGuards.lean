module

public import Euler.PacketShearMotion
public import Euler.PacketGeometryData
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas

@[expose] public section

/-! Consequences of the literal numerical guards for a physical geometry stage. -/

noncomputable section


namespace EulerPacketMovingFrame.PhysicalGeometryData

open Set Real EulerSmoothLimit EulerPacketRay EulerPacketFrameQuantitative

variable {α : Type*} (D : PhysicalGeometryData α)

theorem a_pos : 0 < D.a := by linarith only [D.a_lower]
theorem Theta_pos : 0 < D.Θ := by linarith only [D.Theta_lower]
theorem error_nonneg : 0 ≤ D.error := by unfold error; positivity [D.epsilon_pos, D.Theta_pos, D.d_nonneg]

theorem target_from_sigma : 1/D.σ ≤ D.target := div_le_div_of_nonneg_right (show 1 ≤ D.y⁻¹ by
      rw [← one_div]
      apply (le_div_iff₀ D.y_pos).2
      linarith only [D.y_small]) D.sigma_pos.le

theorem target_one : 1 ≤ D.target := ((le_div_iff₀ D.sigma_pos).2 (by linarith only [D.sigma_small]) : 1 ≤ 1/D.σ).trans D.target_from_sigma

theorem target_pos : 0 < D.target := lt_of_lt_of_le zero_lt_one D.target_one
theorem horizon_one : 1 ≤ D.H := D.target_one.trans D.target_le_horizon
theorem horizon_pos : 0 < D.H := lt_of_lt_of_le zero_lt_one D.horizon_one
theorem target_le_Theta : D.target ≤ D.Θ := D.target_le_horizon.trans D.horizon_le_Theta

theorem sigma_Theta : 1 ≤ D.σ*D.Θ := by
  linarith only [((div_le_iff₀ D.sigma_pos).1 (D.target_from_sigma.trans D.target_le_Theta))]

theorem target_scale : 1 ≤ D.σ^2*D.target^2 := by
  have h : 1 ≤ D.σ*D.target := by
    linarith only [((div_le_iff₀ D.sigma_pos).1 D.target_from_sigma)]
  linarith only [(mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ D.σ*D.target))]

theorem time_mem {τ} (hτ : τ ∈ Icc 0 D.H) : D.time τ ∈ D.S :=
  D.time_maps ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩

theorem target_time_mem : D.targetTime ∈ D.S :=
  D.time_mem ⟨D.target_pos.le, D.target_le_horizon⟩

theorem error_le_half : D.error ≤ 1/2 := by
  have hp := scaled_power_le D.Theta_lower
    ((by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge) D.error_nonneg
    (by decide : 0 ≤ 40)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  norm_num only [pow_zero, mul_one] at hp
  linarith only [hp, hs]

theorem error_le_one : D.error ≤ 1 := D.error_le_half.trans (by norm_num)

theorem epsilon_le_error : D.ε ≤ D.error := by
  unfold error
  linarith only [(mul_le_mul_of_nonneg_left (show 1 ≤ D.Θ*(4*D.G)^2 by
      simpa [one_mul] using mul_le_mul D.Theta_lower (show 1 ≤ (4*D.G)^2 by linarith only [D.G_lower, sq_nonneg (D.G-1)])
        (by norm_num : (0:ℝ) ≤ 1) D.Theta_pos.le) D.epsilon_pos.le), D.d_nonneg, D.epsilon_pos]

theorem epsilon_le_one : D.ε ≤ 1 := D.epsilon_le_error.trans D.error_le_one

theorem ray_error_small : 800*D.error*D.Θ^5 ≤ 1/2 := by
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  linarith only [(scaled_power_le D.Theta_lower
      ((by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge) D.error_nonneg
      (by decide : 5 ≤ 40)), hs]

theorem relative_error_small : neighborStabilityConstant*D.error*D.Θ^29 ≤ 1/2 := by
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  linarith only [(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 29 ≤ 40))
      (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge : 0 ≤ neighborStabilityConstant) D.error_nonneg)), hs]

theorem scalar_error_small : 4*exp 6*(400000000*D.error*D.Θ^29) ≤ 1 := by
  have hr := D.relative_error_small
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 29 ≤ 40))
    (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge : 0 ≤ neighborStabilityConstant) D.error_nonneg)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  unfold neighborStabilityConstant at hp hs hr
  linarith only [hp, hs, hr]

theorem propagator_small : 8000000*D.error*D.Θ^21 ≤ 1 := by
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  linarith only [(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 21 ≤ 40)) D.error_nonneg), (mul_nonneg (show 0 ≤ neighborStabilityConstant-8 by linarith only [neighborStabilityConstant_ge]) (mul_nonneg D.error_nonneg (pow_nonneg D.Theta_pos.le 40))), hs]

theorem action_error ξ {τ} (hτ : τ ∈ Icc 0 D.H) :
    ∀ i j, |scaledAction (D.M ξ (D.time τ)) D.m D.v D.a D.ε (D.time τ) i j-
      idealVelocityEntry (D.σ^2) i j| ≤ 3*D.error := ((physical_matrix_errors D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg
      D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
      D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
      (D.E_bound ξ) (D.parent_decomposition ξ) D.initial_coupling D.initial_tilt D.initial_shear).2 τ ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩).2.1

theorem target_shear_lower : D.a/(2*D.ε^2) ≤ D.targetShear := by
  have hb := (abs_le.1 ((physical_shear_motion_bound D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg
      D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
      D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
      (D.E_bound D.center) D.initial_coupling D.initial_tilt D.initial_shear).2 D.target ⟨D.target_pos.le, D.target_le_Theta⟩)).1
  apply (div_le_iff₀ (show 0 < 2*D.ε^2 by positivity [D.epsilon_pos])).2
  linarith only [((le_div_iff₀ D.a_pos).1 (show 1/2 ≤ D.ε^2*D.targetShear/D.a by
      change -D.error ≤ D.ε^2*D.targetShear/D.a-1 at hb
      linarith only [hb, D.error_le_half]))]

theorem target_shear_pos : 0 < D.targetShear :=
  lt_of_lt_of_le (by positivity [D.a_pos, D.epsilon_pos]) D.target_shear_lower

theorem compression_domination :
    30*(‖D.B D.targetTime‖+‖D.E D.center D.targetTime‖)*D.target < D.targetShear*D.ε := by
  have hA := D.compression_guard
  change 60*(D.G+D.d)*D.target*D.ε < D.a at hA
  have hB := mul_le_mul_of_nonneg_right D.target_shear_lower D.epsilon_pos.le
  rw [(show (D.a/(2*D.ε^2))*D.ε = D.a/(2*D.ε) by field_simp [ne_of_gt D.epsilon_pos])] at hB
  exact (show 30*(‖D.B D.targetTime‖+‖D.E D.center D.targetTime‖)*D.target ≤
      30*(D.G+D.d)*D.target by linarith only [(mul_le_mul_of_nonneg_right (add_le_add (D.B_bound _ D.target_time_mem) (D.E_bound D.center _ D.target_time_mem)) (show 0 ≤ 30*D.target by positivity [D.target_pos]))]).trans_lt (((lt_div_iff₀ (show 0 < 2*D.ε by positivity [D.epsilon_pos])).2 (by linarith only [hA]) : 30*(D.G+D.d)*D.target < D.a/(2*D.ε)).trans_le hB)

end EulerPacketMovingFrame.PhysicalGeometryData
