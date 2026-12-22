import PaperAlignment.KineticSeries

/-! The local insertion series tested against the physical Hessian contraction. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingChargeBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



theorem weak_of_cube_tests (G : KineticMatrix)
    (u f : EuclideanRealL2) (L : EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    (h : Coordinates 4 → ℝ) (hh : MemLp h 2 volume)
    (B : ℕ → Coordinates 4 → ℝ) (μ : ℝ)
    (hB : ∀ n, Integrable (fun x => B n x*u x))
    (hSum : Summable (fun n => ∫ x,‖B n x*u x‖))
    (hEq : ∀ k : RareWeakPDETest,
      ⟪image G k,u⟫_ℝ + ⟪k.asLp,L u⟫_ℝ - (∫ x,h x*k.value x*u x) +
        (∑' i, μ*(∫ x,k.value x*B i x*u x)) = ⟪k.asLp,f⟫_ℝ) :
    WeakElliptic G u (fun x => f x-(L u) x+h x*u x-μ*rareSummedAddedPotential B x*u x) := by
  intro k
  let v := L u
  let Q := rareSummedAddedPotential B
  have hK : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hD : MemLp (negative G k) 2 volume :=
    (Lp.memLp (image G k)).ae_eq (image_coe G k)
  have he : image G k = hD.toLp (negative G k) :=
    Lp.ext ((image_coe G k).trans hD.coeFn_toLp.symm)
  have hF := (Lp.memLp f).integrable_mul hK
  have hV := (Lp.memLp v).integrable_mul hK
  change Integrable (fun x => f x*k.value x) at hF
  change Integrable (fun x => v x*k.value x) at hV
  have hHu : Integrable (fun x => h x*u x) := hh.integrable_mul (Lp.memLp u)
  have hH := integrable_mul_rareWeakPDETest k hHu
  have hQ := integrable_mul_rareWeakPDETest k (integrable_rareSummedAddedPotential_mul B u hB hSum)
  change Integrable (fun x => Q x*u x*k.value x) at hQ
  have hTest := hEq k
  rw [he] at hTest
  change ⟪hD.toLp (negative G k),u⟫_ℝ + ⟪hK.toLp k.value,v⟫_ℝ -
      (∫ x,h x*k.value x*u x)+(∑' i, μ*(∫ x,k.value x*B i x*u x)) =
    ⟪hK.toLp k.value,f⟫_ℝ at hTest
  rw [← rareL2_test_pairing u hD,← rareL2_test_pairing v hK,← rareL2_test_pairing f hK,
    rareSummedAddedPotential_test_pairing B u k hB hSum μ] at hTest
  have hHuEq : (∫ x,h x*k.value x*u x) = ∫ x,h x*u x*k.value x :=
    integral_congr_ae (.of_forall fun x => by ring)
  rw [hHuEq] at hTest
  have hR : (∫ x,(f x-v x+h x*u x-μ*Q x*u x)*k.value x) =
      (∫ x,f x*k.value x)-(∫ x,v x*k.value x)+(∫ x,h x*u x*k.value x)-μ*(∫ x,Q x*u x*k.value x) := by
    have hPoint (x : Coordinates 4) :
        (f x-v x+h x*u x-μ*Q x*u x)*k.value x =
          (f x*k.value x-v x*k.value x+h x*u x*k.value x)-μ*(Q x*u x*k.value x) := by ring
    simp_rw [hPoint]
    have hFV : Integrable (fun x => f x*k.value x-v x*k.value x) := hF.sub hV
    have hFVH : Integrable (fun x => f x*k.value x-v x*k.value x+h x*u x*k.value x) := hFV.add hH
    rw [integral_sub hFVH (hQ.const_mul μ),integral_add hFV hH,integral_sub hF hV,integral_const_mul]
  change (∫ x,u x*negative G k x) = ∫ x,(f x-v x+h x*u x-μ*Q x*u x)*k.value x
  rw [hR]
  linarith only [hTest]


end Critical.Modes.Anisotropic
