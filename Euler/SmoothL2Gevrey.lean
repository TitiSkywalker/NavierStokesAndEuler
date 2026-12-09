module

public import Euler.PacketParentLabelBudgets
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.Grind.Cases
public import Init.Grind.Ext
public import Init.Grind.Tactics
public import Init.Notation
public import Init.Prelude
public import Init.SimpLemmas
public import Euler.LpSmoothFieldAlgebra
public import Euler.ParameterSobolevCoefficient

@[expose] public section

/-! Ordinary spatial L² tensor bounds imply the actual classical label
Sobolev word bounds. The finite Sobolev order contributes only a fixed
polynomial amplitude and one fixed enlargement of the radius. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory EulerSmoothLimit EulerMeanClassicalWordBounds
  EulerParameterWordGevrey EulerGevrey
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def HasJetBound (A : SmoothL2Field V) (C R : ℝ) : Prop :=
  ∀ n, ‖A.jetLp n‖ ≤ C*R^n*(n.factorial : ℝ)^2

theorem norm_jetLp (A : SmoothL2Field V) n :
    ‖A.jetLp n‖ = (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal :=
  Lp.norm_toLp _ _

theorem hasJetBound_iff (A : SmoothL2Field V) C R :
    A.HasJetBound C R ↔ ∀ n,
      (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal ≤
        C*R^n*(n.factorial : ℝ)^2 := by
  simp [HasJetBound,norm_jetLp]

theorem HasJetBound.mono {A : SmoothL2Field V} {C R D S}
    (h : A.HasJetBound C R) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) : A.HasJetBound D S := by
  intro n
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hCD (pow_le_pow_left₀ hR hRS n) (pow_nonneg hR n) (hC.trans hCD))
    (sq_nonneg _))

theorem HasJetBound.add {A B : SmoothL2Field V} {C D R}
    (hA : A.HasJetBound C R) (hB : B.HasJetBound D R) :
    (addField A B).HasJetBound (C+D) R := by
  intro n
  rw [jetLp_addField]
  exact (norm_add_le _ _).trans ((add_le_add (hA n) (hB n)).trans_eq (by ring))

theorem classicalBlockSize_of_jet_bound {ι} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1)
    q (A : SmoothL2Field Space) C R (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : A.HasJetBound C R) n :
    classicalBlockSize directions q A.toLp A.translation_contDiff n ≤
      sobolevCoefficientAmplitude ι q R C*
        (sobolevCoefficientRadius ι R)^n*(n.factorial : ℝ)^2 := by
  apply (classicalBlockSize_eq directions q A.toLp A.translation_contDiff n).trans_le
  exact (show block directions q (fun a => translation a A.toLp) n 0 ≤
      coefficientBlock directions q (fun a => translation a A.toLp) n 0 by
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ)^q)
        (block_nonneg directions q (fun a => translation a A.toLp) n 0))).trans (by simpa [majorant,Nat.add_zero,mul_assoc] using (coefficientBlock_of_tensor_bound directions hd q
      (fun a => translation a A.toLp) A.translation_contDiff R C hR hC
      (fun j a => (A.norm_iteratedFDeriv_translation_le j a).trans
        (by simpa [majorant,Nat.add_zero,mul_assoc] using hb j)) n 0))

theorem hasLabelBound_of_jet_bound A C R K
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : A.HasJetBound C R)
    (hamp : sobolevCoefficientAmplitude (Fin 3) 6 R C ≤ K)
    (hrad : sobolevCoefficientRadius (Fin 3) R ≤ K) :
    EulerPacketParentLabelBounds.HasLabelBound K A := by
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 3) R hR
  intro n
  apply (classicalBlockSize_of_jet_bound EulerPacketParentLabelBounds.direction
      (by intro i; simp [EulerPacketParentLabelBounds.direction]) 6 A C R hC hR hb n).trans
  simpa [pow_succ,mul_comm K] using
    mul_le_mul_of_nonneg_right (mul_le_mul hamp (pow_le_pow_left₀ hr hrad n) (pow_nonneg hr n) ((sobolevCoefficientAmplitude_nonneg (ι := Fin 3) 6 R C hR hC).trans hamp)) (sq_nonneg (n.factorial : ℝ))

end EulerLpTranslation.SmoothL2Field
