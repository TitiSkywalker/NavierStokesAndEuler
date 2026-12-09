module

public import Euler.PacketPiola
public import Aesop.BuiltinRules
public import Init.Coe
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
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
public import Init.Tactics
open EuclideanSpace

@[expose] public section

/-!
Curl in the constant lifted directions `(κ eᵢ, m₀ᵢ)` on the actual periodic
cylinder.  Mixed covering derivatives commute, so its lifted divergence
vanishes.  Compact smooth potentials also produce members of the existing
closed divergence-free Bochner L² space.
-/

noncomputable section


namespace EulerPacketPiola

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanBoundary
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerLiftedWeakDerivative EulerLiftedCurl
open scoped ContDiff

variable (period : ℝ)

def liftedCurl (κ : ℝ) (m : Vector3) (Q : LiftDomain period → Vector3)
    (x : LiftDomain period) : Vector3 :=
  curlMatrix ((fieldFDeriv period Q x).comp (EulerGraphPullback.liftedDirection κ m))

theorem component_smooth (Q : LiftDomain period → Vector3)
    (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) i x :
    ContDiff ℝ ∞ (localFieldLift period (Q · i) x) :=
  (proj i : Vector3 →L[ℝ] ℝ).contDiff.comp (hQ x)

theorem component_compact (Q : LiftDomain period → Vector3) (hQ : HasCompactSupport Q)
    i : HasCompactSupport (Q · i) :=
  hQ.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset (g := fun v : Vector3 => v i) rfl Q)

variable [Fact (0 < period)]

def liftedCurlLp (κ : ℝ) (m : Vector3) (Q : LiftDomain period → Vector3)
    (hc : HasCompactSupport Q) (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) :
    LiftL2 period :=
  curlTestLp period κ m 0 1 (Q · 2) (component_compact period Q hc 2) (component_smooth period Q hQ 2) +
  curlTestLp period κ m 1 2 (Q · 0) (component_compact period Q hc 0) (component_smooth period Q hQ 0) +
  curlTestLp period κ m 2 0 (Q · 1) (component_compact period Q hc 1) (component_smooth period Q hQ 1)

theorem liftedCurlLp_ae κ m (Q : LiftDomain period → Vector3)
    hc hQ :
    (liftedCurlLp period κ m Q hc hQ : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      liftedCurl period κ m Q := by
  let a := curlTestLp period κ m 0 1 (Q · 2) (component_compact period Q hc 2) (component_smooth period Q hQ 2)
  let b := curlTestLp period κ m 1 2 (Q · 0) (component_compact period Q hc 0) (component_smooth period Q hQ 0)
  let c := curlTestLp period κ m 2 0 (Q · 1) (component_compact period Q hc 1) (component_smooth period Q hQ 1)
  filter_upwards [Lp.coeFn_add (a + b) c, Lp.coeFn_add a b,
    curlTestLp_ae period κ m 0 1 (Q · 2) (component_compact period Q hc 2) (component_smooth period Q hQ 2),
    curlTestLp_ae period κ m 1 2 (Q · 0) (component_compact period Q hc 0) (component_smooth period Q hQ 0),
    curlTestLp_ae period κ m 2 0 (Q · 1) (component_compact period Q hc 1) (component_smooth period Q hQ 1)]
    with x hA hab ha hb hc'
  change (a + b + c) x = _
  change (a + b + c) x = (a + b) x + c x at hA
  change (a + b) x = a x + b x at hab
  rw [hA, hab, ha, hb, hc', (fun κ m Q
      (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) ↦ show liftedCurl period κ m Q = fun x =>
        curlTest period κ m 0 1 (Q · 2) x +
        curlTest period κ m 1 2 (Q · 0) x +
        curlTest period κ m 2 0 (Q · 1) x by
      funext x
      ext i
      rw [(fun κ m Q
          (hQ : ∀ x, ContDiff ℝ ∞ (localFieldLift period Q x)) x i ↦ show liftedCurl period κ m Q x i =
            fieldDerivative period (coordinateDirection κ m (i + 1)) (Q · (i + 2)) x -
            fieldDerivative period (coordinateDirection κ m (i + 2)) (Q · (i + 1)) x by
          rw [(fun κ m Q
              x i ↦ show liftedCurl period κ m Q x i =
                (fieldDerivative period (coordinateDirection κ m (i + 1)) Q x) (i + 2) -
                (fieldDerivative period (coordinateDirection κ m (i + 2)) Q x) (i + 1) by
              simp [liftedCurl, curlMatrix, ContinuousLinearMap.comp_apply, (fun κ m i ↦ show EulerGraphPullback.liftedDirection κ m (single i 1) =
                    coordinateDirection κ m i by
                  rw [EulerGraphPullback.liftedDirection_apply]
                  simp [coordinateDirection, inner_single_right, conj_trivial, one_mul])]
              rfl)]
          congr 1
          · exact (fieldDerivative_linear period (proj (i + 2)) Q hQ _ x).symm
          · exact (fieldDerivative_linear period (proj (i + 1)) Q hQ _ x).symm) κ m Q hQ]
      fin_cases i <;>
        norm_num [curlTest, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          single, Pi.single_apply, Fin.add_def, Fin.ext_iff]
      · rfl
      · grind
      · change
          fieldDerivative period (coordinateDirection κ m 0) (Q · 1) x -
            fieldDerivative period (coordinateDirection κ m 1) (Q · 0) x =
          -fieldDerivative period (coordinateDirection κ m 1) (Q · 0) x +
            fieldDerivative period (coordinateDirection κ m 0) (Q · 1) x
        ring) κ m Q hQ]

/-- Compact lifted curls belong to the actual closed constraint space used by the correction. -/
theorem liftedCurlLp_mem κ m Q
    hc hQ :
    liftedCurlLp period κ m Q hc hQ ∈ divergenceFreeSpace period κ m := by
  intro p hp
  simp [liftedCurlLp, inner_add_right]
  rw [gradient_curl_pairing period κ m 0 1 _ _ _ hp,
    gradient_curl_pairing period κ m 1 2 _ _ _ hp,
    gradient_curl_pairing period κ m 2 0 _ _ _ hp]
  ring

end EulerPacketPiola
