module

public import Euler.SmoothFlowParity
public import Euler.SmoothTimeFieldParity
public import Euler.ParentParticleInverse
public import Init.Coe
public import Init.Core
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Init.Tactics
public import Euler.MeanPacketReflection
open EulerLiftedGradientSpace

@[expose] public section

/-! Oddness of the actual displacement propagates to its true velocity
and acceleration, fixes the origin, and gives every even source
coefficient used by the packet. The genuine child flow preserves it. -/

noncomputable section

namespace EulerGraphInvariantFlow

open Set EulerLiftedGradientSpace

theorem physicalCoefficient_odd k m T
    A ell
    (ho : ∀ t, Function.Odd (A.field t : LiftTangent → LiftTangent)) t :
    Function.Odd ((physicalCoefficient k m T A ell).field t : Vector3 → Vector3) := by
  intro x
  simp only [physicalCoefficient_apply,smul_neg,map_neg]
  rw [ho t (graphLinear k m (ell⁻¹ • x))]
  simp only [Prod.fst_neg,smul_neg]

end EulerGraphInvariantFlow

namespace EulerParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerGraphInvariantFlow EulerSmoothBanachFlow
  EulerTimeIntervalRestriction

structure OddData (A : Parent) : Prop where
  displacement : ∀ t, Function.Odd (A.displacement.field t : Space → Space)

namespace OddData

variable {A : Parent} (O : OddData A)

include O

theorem velocity t : Function.Odd (A.velocity.field t : Space → Space) :=
  A.displacement_time.odd A.T_pos O.displacement t

theorem acceleration t : Function.Odd (A.acceleration.field t : Space → Space) :=
  A.velocity_time.odd A.T_pos O.velocity t

theorem position_odd t : Function.Odd (A.position t) := by
  intro x
  change -x+A.displacement.field t (-x) = -(x+A.displacement.field t x)
  rw [O.displacement t x,neg_add]

theorem position_zero t : A.position t 0=0 := by
  ext i
  have hi : Function.Odd (fun x => (A.position t x) i) :=
    fun x => congrArg (fun v => v i) (O.position_odd t x)
  exact hi.map_zero

theorem frame_even t : Function.Even (A.frame.field t : Space → Space →L[ℝ] Space) := by
  intro x
  simp only [A.frame_apply, smul_neg, SmoothTimeField.fderiv_even_of_odd _ (A.displacement.smooth t) (O.displacement t) (A.ell • x)]

theorem first_even t : Function.Even (A.first.field t : Space → Space →L[ℝ] Space) := by
  intro x
  rw [A.first_apply,A.first_apply,smul_neg,
    SmoothTimeField.fderiv_even_of_odd _ (A.velocity.smooth t) (O.velocity t) (A.ell • x)]

theorem inverse_even t : Function.Even (A.inverse.field t : Space → Space →L[ℝ] Space) := by
  intro x
  rw [A.inverse_apply,A.inverse_apply,O.frame_even t x]

theorem strain_even t : Function.Even (A.strain.field t : Space → Space →L[ℝ] Space) := by
  intro x
  simp only [A.strain_apply, O.first_even t x, O.inverse_even t x]

theorem curvature_even t : Function.Even (A.curvature.field t : Space → Space →L[ℝ] Space) := by
  intro x
  rw [A.curvature_apply,A.curvature_apply,(show Function.Even (A.second.field t : Space → Space →L[ℝ] Space) by
      intro x
      rw [A.second_apply,A.second_apply,smul_neg,
        SmoothTimeField.fderiv_even_of_odd _ (A.acceleration.smooth t) (O.acceleration t) (A.ell • x)]) x,O.inverse_even t x]

theorem initialStrain_even : Function.Even (A.initialStrain.field : Space → Space →L[ℝ] Space) := by
  intro x
  rw [A.initialStrain_apply,A.initialStrain_apply,O.first_even A.zeroTime x]

theorem meanEvenData H : EulerMeanPacketProvider.EvenData (A.meanData H) where
  frame := O.frame_even
  frameDerivative := O.first_even
  curvature := O.curvature_even
  initialStrain := O.initialStrain_even
  strain := O.strain_even

theorem restrictTime S hS hST : OddData (A.restrictTime S hS hST) where
  displacement t := O.displacement (initialInclusion A.T S hST t)

theorem child {P} [Fact (0 < P)] (G : EulerPhysicalGraphFlowBounds.Data P A.T)
    (ho : ∀ t, Function.Odd (G.A.field t : LiftTangent → LiftTangent))
    k (m : Space) hgraph
    nextEll hnext hnext1 :
    OddData (A.child G k m hgraph nextEll hnext hnext1) := by
  have hd (t : Icc (0 : ℝ) A.T) :
      Function.Odd ((G.physicalDisplacementCoefficient k m A.ell).field t : Space → Space) :=
    physicalCoefficient_odd k m A.T G.coverDisplacementCoefficient A.ell (fun t ↦ show Function.Odd (G.coverDisplacementCoefficient.field t :
        LiftTangent → LiftTangent) by
        intro z
        rw [G.coverDisplacementCoefficient_apply,G.coverDisplacementCoefficient_apply,
          forward_odd A.T G.time_nonneg G.A ho t]
        abel) t
  constructor
  intro t x
  change A.displacement.field t (-x+(G.physicalDisplacementCoefficient k m A.ell).field t (-x))+
    (G.physicalDisplacementCoefficient k m A.ell).field t (-x) =
      -(A.displacement.field t (x+(G.physicalDisplacementCoefficient k m A.ell).field t x)+
        (G.physicalDisplacementCoefficient k m A.ell).field t x)
  rw [hd t x,← neg_add,O.displacement t (x+(G.physicalDisplacementCoefficient k m A.ell).field t x),neg_add]

end OddData

namespace ParticleInverse

variable {A : Parent} (I : ParticleInverse A) (O : OddData A)

include O

theorem odd t : Function.Odd (I.field t) := by
  intro x
  have h := I.left_inverse t (-I.field t x)
  rw [O.position_odd t (I.field t x),I.right_inverse] at h
  exact h

theorem zero t : I.field t 0=0 := by
  ext i
  have hi : Function.Odd (fun x => I.field t x i) :=
    fun x => congrArg (fun v => v i) (I.odd O t x)
  exact hi.map_zero

end ParticleInverse
end EulerParentPacketFrames
