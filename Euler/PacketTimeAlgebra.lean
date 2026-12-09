module

public import Euler.PacketCylinderFieldAlgebra
public import Aesop.BuiltinRules
public import Init.BinderPredicates
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude

@[expose] public section

/-! Genuine within-interval time derivatives commute with the finite packet algebra. -/

noncomputable section

namespace EulerPacketCylinderField.TimeDerivative

open Set Finset EulerPacketProfileRecursion EulerVolterraConvolution

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T}
  {raw raw' next next' : VectorField}
  {G : Field P T raw} {G' : Field P T raw'}
  {H : Field P T next} {H' : Field P T next'}

theorem zero : TimeDerivative hT (Field.zero P T) (Field.zero P T) := by
  intro t
  exact hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (0 : EulerLiftedGradientSpace.LiftL2 P)

theorem add (hG : TimeDerivative hT G G') (hH : TimeDerivative hT H H') :
    TimeDerivative hT (G.add H) (G'.add H') := by
  intro t
  exact (hG t).add (hH t)

theorem smul (hG : TimeDerivative hT G G') c :
    TimeDerivative hT (G.smul c) (G'.smul c) := by
  intro t
  exact (hG t).const_smul c

theorem finsetSum {ι} s (f f' : ι → VectorField)
    G (G' : ∀ i, Field P T (f' i))
    (hG : ∀ i ∈ s, TimeDerivative hT (G i) (G' i)) :
    TimeDerivative hT (Field.finsetSum s f G) (Field.finsetSum s f' G') := by
  intro t
  change HasDerivWithinAt (fun r => (∑ i ∈ s, (G i).path) (projIcc 0 T hT r))
    ((∑ i ∈ s, (G' i).path) t) (Icc (0 : ℝ) T) t
  simp [ContinuousMap.sum_apply]
  exact (HasDerivWithinAt.fun_sum (u := s) (fun i hi => hG i hi t))

end EulerPacketCylinderField.TimeDerivative
