module

public import Euler.CylinderFieldReflection
public import Euler.CylinderDirichletNaturality
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Prelude
public import Init.Tactics
public import Euler.TimeLpLinearity

@[expose] public section

/-!
# Joint parity of the constructed cylinder history

Even coefficient fields commute with actual spatial-angular reflection.
The genuine coercive inverse therefore preserves odd forcing, including
its continuous velocity and acceleration representatives.
-/

noncomputable section

namespace EulerCylinderFieldReflection

open ContinuousLinearMap InnerProductSpace EulerLpCylinderTranslation

variable (P : ℝ) [Fact (0 < P)] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem reflection_adjoint : (reflection (V := V) P).toContinuousLinearMap.adjoint =
    (reflection P).toContinuousLinearMap := by
  apply ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [adjoint_inner_left]
  change ⟪u,reflection P v⟫_ℝ = ⟪reflection P u,v⟫_ℝ
  simpa [reflection_involutive] using
    (reflection (V := V) P).inner_map_map (reflection P u) v

end EulerCylinderFieldReflection

namespace EulerCylinderDirichlet.Coefficients

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerTimeLp EulerTimeLpBoundedMap
  EulerLpCylinderTranslation EulerLpCylinderRectangular EulerCylinderFieldReflection
  EulerTransverseGramInverse

variable (P : ℝ) [Fact (0 < P)] {T : ℝ} {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (D : Coefficients T U E)
  (hQ : ∀ t x, D.Q t (-x) = D.Q t x)
  (hQ₁ : ∀ t x, D.Q₁ t (-x) = D.Q₁ t x)
  (hH : ∀ t x, D.H t (-x) = D.H t x)

include hQ hQ₁ hH

theorem continuousVelocity_reflection f t :
    D.velocityPath P (pathLp T D.time_pos.le (pathReflection P f)) t =
      reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  apply D.continuousVelocity_intertwines P D
    (reflection P).toContinuousLinearMap (reflection P).toContinuousLinearMap
    (fun s u => (reflection_fullOperator P (D.Q s) (hQ s) u).symm)
    (fun s u => (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm)
    _ _ (fun s u => (reflection_fullOperator P (D.H s) (hH s) u).symm) f t
  · intro s u
    simp only [reflection_adjoint]
    exact (reflection_fullOperator P (D.Q s) (hQ s) u).symm
  · intro s u
    rw [reflection_adjoint,reflection_adjoint]
    exact (reflection_fullOperator P (D.Q₁ s) (hQ₁ s) u).symm

theorem velocityPath_odd f
    (hf : ∀ t, reflection P (f t) = -f t) t :
    reflection P (D.velocityPath P (pathLp T D.time_pos.le f) t) =
      -(D.velocityPath P (pathLp T D.time_pos.le f) t) := by
  rw [← D.continuousVelocity_reflection P hQ hQ₁ hH f t,(ContinuousMap.ext hf : pathReflection P f = -f)]
  have hn : pathLp T D.time_pos.le (-f) = -(pathLp T D.time_pos.le f) :=
    map_neg (pathLpOperator T D.time_pos.le) f
  simp only [hn, map_neg, ContinuousMap.neg_apply]

theorem physicalVelocity_odd f
    (hf : ∀ t, reflection P (f t) = -f t) t :
    reflection P (D.physicalVelocity P f t) = -(D.physicalVelocity P f t) := by
  change reflection P (fullOperatorMap P (D.Q t) (D.velocityPath P (pathLp T D.time_pos.le f) t)) = _
  simp only [reflection_fullOperator P (D.Q t) (hQ t), D.velocityPath_odd P hQ hQ₁ hH f hf t, map_neg]
  rfl

end EulerCylinderDirichlet.Coefficients
