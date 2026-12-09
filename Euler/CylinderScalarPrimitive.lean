module

public import Euler.CylinderAnglePrimitive
public import Euler.CylinderConstantMap
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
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

/-!
# The genuine scalar angular primitive on cylinder L²

A fixed unit scalar embedding and its norm-one projection transfer the
constructed vector primitive to scalar pressure. Its mixed-translation
commutation and fixed-Hq external-word bound have no radius loss.
-/

noncomputable section

namespace EulerCylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerCylinderConstantMap EulerParameterWordGevrey
open scoped ContDiff

def unitVector : Space := EuclideanSpace.single 0 1

theorem unitVector_norm : ‖unitVector‖ = 1 := by simp [unitVector]

def scalarEmbed : ℝ →L[ℝ] Space := toSpanSingleton ℝ unitVector
def scalarProject : Space →L[ℝ] ℝ := innerSL ℝ unitVector

theorem scalarEmbed_norm : ‖scalarEmbed‖ = 1 := by
  rw [scalarEmbed,norm_toSpanSingleton,unitVector_norm]

theorem scalarProject_norm : ‖scalarProject‖ = 1 := by
  rw [scalarProject,innerSL_apply_norm,unitVector_norm]

@[simp] theorem project_embed r : scalarProject (scalarEmbed r) = r := by
  change ⟪unitVector,r • unitVector⟫_ℝ = r
  rw [inner_smul_right,real_inner_self_eq_norm_sq,unitVector_norm,one_pow,mul_one]

variable (period : ℝ) [Fact (0 < period)]

def embed : CylinderL2 period ℝ →L[ℝ] LiftL2 period := map period scalarEmbed
def project : LiftL2 period →L[ℝ] CylinderL2 period ℝ := map period scalarProject

def primitive : CylinderL2 period ℝ →L[ℝ] CylinderL2 period ℝ :=
  (project period).comp ((EulerCylinderAnglePrimitive.primitive period).comp (embed period))

theorem primitive_norm : ‖primitive period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  change ‖project period (EulerCylinderAnglePrimitive.primitive period (embed period u))‖ ≤ period*‖u‖
  have embed_norm : ‖embed period‖ ≤ 1 := (map_norm period scalarEmbed).trans_eq scalarEmbed_norm
  have project_norm : ‖project period‖ ≤ 1 := (map_norm period scalarProject).trans_eq scalarProject_norm
  calc
    _ ≤ ‖EulerCylinderAnglePrimitive.primitive period (embed period u)‖ :=
      ((project period).le_opNorm _).trans (by
        simpa [one_mul] using mul_le_mul_of_nonneg_right (project_norm) (norm_nonneg _))
    _ ≤ period*‖embed period u‖ := ((EulerCylinderAnglePrimitive.primitive period).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (EulerCylinderAnglePrimitive.primitive_norm period) (norm_nonneg _))
    _ ≤ period*‖u‖ := mul_le_mul_of_nonneg_left (((embed period).le_opNorm u).trans (by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (embed_norm) (norm_nonneg u))) hP.le

/-- All mixed translations commute with the actual scalar primitive. -/
theorem primitive_translation a u :
    primitive period (translate period a u) = translate period a (primitive period u) := by
  change map period scalarProject
      (EulerCylinderAnglePrimitive.primitive period (map period scalarEmbed
        (translate period a u))) = _
  rw [map_translation]
  have hv : EulerCylinderAnglePrimitive.primitive period
      (translate period a (map period scalarEmbed u)) =
      translate period a (EulerCylinderAnglePrimitive.primitive period (map period scalarEmbed u)) :=
    EulerCylinderAnglePrimitive.primitive_translation period (coveringMap period a)
      (map period scalarEmbed u)
  rw [hv,map_translation]
  rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

local instance : NormedAddCommGroup (CylinderL2 period ℝ) := inferInstance
local instance : NormedSpace ℝ (CylinderL2 period ℝ) := inferInstance
local instance : NormedAddCommGroup C(K,CylinderL2 period ℝ) := inferInstance
local instance : NormedSpace ℝ C(K,CylinderL2 period ℝ) := inferInstance

def pathPrimitive : C(K,CylinderL2 period ℝ) →L[ℝ] C(K,CylinderL2 period ℝ) :=
  (primitive period).compLeftContinuous ℝ K

theorem pathPrimitive_norm : ‖pathPrimitive (K := K) period‖ ≤ period := by
  have hP : 0 < period := Fact.out
  apply opNorm_le_bound _ hP.le
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hP.le (norm_nonneg u))).2
  intro t
  exact ((primitive period).le_opNorm (u t)).trans
    ((mul_le_mul_of_nonneg_right (primitive_norm period) (norm_nonneg (u t))).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hP.le))

omit [CompactSpace K] in
theorem pathPrimitive_translation a (u : C(K,CylinderL2 period ℝ)) :
    pathPrimitive period (pathTranslate period a u) = pathTranslate period a (pathPrimitive period u) := by
  apply ContinuousMap.ext
  intro t
  exact primitive_translation period a (u t)

theorem pathPrimitive_orbit_contDiff (u : C(K,CylinderL2 period ℝ))
    (hu : ContDiff ℝ ∞ (fun a => pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a => pathTranslate period a (pathPrimitive period u)) := by
  rw [(funext (fun a => (pathPrimitive_translation period a u).symm) : (fun a => pathTranslate period a (pathPrimitive period u)) =
      (fun a => pathPrimitive period (pathTranslate period a u)))]
  apply (pathPrimitive period).contDiff.comp hu

theorem pathPrimitive_block_le {ι} [Fintype ι] (directions : ι → LiftTangent) q
    (u : C(K,CylinderL2 period ℝ)) (hu : ContDiff ℝ ∞ (fun a => pathTranslate period a u))
    n a :
    block directions q (fun b => pathTranslate period b (pathPrimitive period u)) n a ≤
      period*block directions q (fun b => pathTranslate period b u) n a := by
  simp only [(funext (fun b => (pathPrimitive_translation period b u).symm) : (fun b => pathTranslate period b (pathPrimitive period u)) = (fun b => pathPrimitive period (pathTranslate period b u)))]
  exact (block_comp_clm_le (P := LiftTangent) (E := C(K,CylinderL2 period ℝ))
    (F := C(K,CylinderL2 period ℝ)) directions q (pathPrimitive (K := K) period)
    (fun b => pathTranslate period b u) hu n a).trans
    (mul_le_mul_of_nonneg_right (pathPrimitive_norm (K := K) period)
      (block_nonneg directions q (fun b => pathTranslate period b u) n a))

end EulerCylinderScalarPrimitive
