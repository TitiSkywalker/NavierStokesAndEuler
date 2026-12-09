module

public import NavierStokes.ConeAlgebra
public import Aesop.BuiltinRules
public import Batteries.Logic
public import Init.BinderPredicates
public import Init.Core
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
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Widget.Calc
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Compact-family uniformity and stability of the stress cone

The input functions are actual continuous functions on a compact parameter
set. Uniform margins, a single amplitude threshold, and a common perturbation
radius are conclusions of the theorems, not assumptions.
-/

noncomputable section

open Set
open NavierStokes.ConeAlgebra

namespace NavierStokes.UniformCone

variable {X : Type*} [TopologicalSpace X]

theorem continuousOn_max {K} {f g : X → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ContinuousOn (fun x => max (f x) (g x)) K :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

/-- Compact normalized data give one amplitude threshold for the entire family. -/
theorem compact_normalized_cone {K} (hK : IsCompact K)
    {c j v : X → ℝ} (hc : ContinuousOn c K) (hj : ContinuousOn j K)
    (hv : ContinuousOn v K) (hcpos : ∀ x ∈ K, 0 < c x)
    (hmargin : ∀ x ∈ K, (v x - 2) * j x ^ 2 < 2 * c x ^ 2) :
    ∃ ε p₀, 0 < ε ∧ 0 ≤ p₀ ∧
      (∀ x ∈ K, ε ≤ c x ∧ ε ≤ 2 * c x ^ 2 - (v x - 2) * j x ^ 2) ∧
      ∀ p, p₀ < p → ∀ x ∈ K,
        2 < p * c x ∧ v x < coneBound (p * c x) (p * j x) := by
  let d : X → ℝ := fun x => 2 * c x ^ 2 - (v x - 2) * j x ^ 2
  have hd : ContinuousOn d K :=
    (continuousOn_const.mul (hc.pow 2)).sub ((hv.sub continuousOn_const).mul (hj.pow 2))
  have hA : ∀ x ∈ K, 0 < d x := fun x hx => sub_pos.2 (hmargin x hx)
  obtain ⟨εc, hεc, hεcbound⟩ := IsCompact.exists_forall_le' hK hc hcpos
  obtain ⟨εd, hεd, hεdbound⟩ := IsCompact.exists_forall_le' hK hd hA
  let threshold : X → ℝ := fun x =>
    max 0 (max (2 / c x) (max (v x / c x) (4 * c x * v x / d x)))
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (show ContinuousOn threshold K by
      apply continuousOn_max continuousOn_const
      apply continuousOn_max
      · exact continuousOn_const.div hc (fun x hx => ne_of_gt (hcpos x hx))
      · apply continuousOn_max
        · exact hv.div hc (fun x hx => ne_of_gt (hcpos x hx))
        · exact ((continuousOn_const.mul hc).mul hv).div hd
            (fun x hx => ne_of_gt (hA x hx)))).bddAbove
  refine ⟨min εc εd, max 0 B, lt_min hεc hεd, le_max_left _ _, ?_, ?_⟩
  · aesop
  · intro p hp x hx
    have htx : threshold x < p :=
      lt_of_le_of_lt ((hB (mem_image_of_mem threshold hx)).trans (le_max_right _ _)) hp
    have hP : 2 < p * c x := (div_lt_iff₀ (hcpos x hx)).1 (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _) : 2 / c x ≤ threshold x) htx)
    refine ⟨hP, finite_amplitude_cone (lt_of_le_of_lt (le_max_left _ _ : 0 ≤ threshold x) htx) hP ?_ ?_⟩
    · exact (div_lt_iff₀ (hcpos x hx)).1 (lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) : v x / c x ≤ threshold x) htx)
    · exact (div_lt_iff₀ (hA x hx)).1 (lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) : 4 * c x * v x / d x ≤ threshold x) htx)

/-- The eventual relaxed-cone inequalities have uniform positive additive
gaps, independent both of the parameter and of the large amplitude. -/
theorem compact_normalized_cone_gap {K} (hK : IsCompact K)
    {c j v : X → ℝ} (hc : ContinuousOn c K) (hj : ContinuousOn j K)
    (hv : ContinuousOn v K) (hcpos : ∀ x ∈ K, 0 < c x)
    (hmargin : ∀ x ∈ K, (v x - 2) * j x ^ 2 < 2 * c x ^ 2) :
    ∃ η p₀, 0 < η ∧ 0 ≤ p₀ ∧ ∀ p, p₀ < p → ∀ x ∈ K,
      2 + η < p * c x ∧ v x + η < coneBound (p * c x) (p * j x) := by
  obtain ⟨ε, _, hε, _, hA, _⟩ := compact_normalized_cone hK hc hj hv hcpos hmargin
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hj.pow 2)).bddAbove
  let M : ℝ := max 0 B + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left (0 : ℝ) B]
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hM)
  obtain ⟨_, p₁, _, hp₁, _, hD⟩ := compact_normalized_cone hK hc hj
    (hv.add continuousOn_const) hcpos (show ∀ x ∈ K, (v x + η - 2) * j x ^ 2 < 2 * c x ^ 2 by
        intro x hx
        have hηj : η * j x ^ 2 ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_left (show j x ^ 2 ≤ M by
              calc
                j x ^ 2 ≤ B := hB (mem_image_of_mem (j · ^ 2) hx)
                _ ≤ max 0 B := le_max_right _ _
                _ ≤ M := by dsimp [M]; linarith) hη.le).trans_eq (show η * M = ε / 2 by
              dsimp [η]
              field_simp [ne_of_gt hM])
        have hd := (hA x hx).2
        linarith)
  refine ⟨η, max p₁ ((2 + η) / ε), hη,
    hp₁.trans (le_max_left _ _), fun p hp x hx => ?_⟩
  have hC : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  refine ⟨lt_of_lt_of_le ((div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_right _ _) hp) : 2 + η < p * ε) (mul_le_mul_of_nonneg_left (hA x hx).1 (lt_of_le_of_lt hp₁ hC : 0 < p).le), ?_⟩
  exact (hD p hC x hx).2

/-- Equation (11), with a common positive additive gap in both relaxed-cone
inequalities for every parameter and every sufficiently large amplitude. -/
theorem compact_equation_eleven_gap {K} (hK : IsCompact K)
    {a b w : X → ℝ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hw : ContinuousOn w K) (hapos : ∀ x ∈ K, 0 < a x)
    (hfirst : ∀ x ∈ K, 0 < a x - b x * w x)
    (hsecond : ∀ x ∈ K,
      2 * b x * w x + b x ^ 2 / a x + (a x - 2) * w x ^ 2 < 2) :
    ∃ η p₀, 0 < η ∧ 0 ≤ p₀ ∧ ∀ p, p₀ < p → ∀ x ∈ K,
      2 + η < p * (1 - b x * w x / a x) ∧
        a x * (1 + (b x / a x) ^ 2) + η <
          coneBound (p * (1 - b x * w x / a x)) (p * (w x + b x / a x)) := by
  have hA : ∀ x ∈ K, a x ≠ 0 := fun x hx => ne_of_gt (hapos x hx)
  apply compact_normalized_cone_gap hK
  · exact continuousOn_const.sub ((hb.mul hw).div ha hA)
  · exact hw.add (hb.div ha hA)
  · exact ha.mul (continuousOn_const.add ((hb.div ha hA).pow 2))
  · simp_all [div_lt_one]
  · intro x hx
    have h := normalized_test_negative (hapos x hx) (hsecond x hx)
    linarith

/-- Coordinates `(P,J,v)` for a stress cone datum, with the product metric. -/
abbrev ConeDatum := ℝ × ℝ × ℝ

/-- The exact open true cone, retaining the square-root inequality. -/
def trueCone : Set ConeDatum :=
  {z | 2 < z.2.2 ∧ 2 < z.1 ∧ z.2.2 < coneBound z.1 z.2.1}

theorem continuous_coneBound : Continuous (fun z : ConeDatum => coneBound z.1 z.2.1) := by
  unfold coneBound
  exact (continuous_fst.add ((continuous_fst.comp continuous_snd).pow 2 |>.div_const 4)).sub
    (((continuous_fst.comp continuous_snd).abs).mul
      (((continuous_fst.sub continuous_const).div_const 2).add
        ((continuous_fst.comp continuous_snd).pow 2 |>.div_const 16)).sqrt)

theorem isOpen_trueCone : IsOpen trueCone := (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_coneBound))

end NavierStokes.UniformCone
