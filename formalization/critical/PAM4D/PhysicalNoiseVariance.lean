import PAM4D.ConstantNoiseMode
import PAM4D.NoiseMultiplication

/-! Physical L⁻⁴ variance of linear mollified white-noise observations. -/

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PAM4D

set_option maxHeartbeats 650000 in
/-- A real endpoint test bounded by L⁻⁴ has variance at most the square
of the physical mollifier's L¹ mass times L⁻⁴. -/
theorem torusMollifiedNoise_linearMode_secondMoment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} [Fact (0 < L)]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {M : ℝ} (hφ : Measurable φ) (hφS : ∀ x, |φ x| ≤ M)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
    (hV : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hφS x))
    {B : Ω → ℝ} (hB : MemLp B 2 P) (hξB : ∀ x ω, |ξ x ω| ≤ B ω)
    (w : PAMTorus L → ℝ) (hw : Measurable w) (hwB : ∀ x, |w x| ≤ L⁻¹ ^ (4 : ℕ)) :
    (∫ ω, (∫ x, w x * ξ x ω) ^ 2 ∂P) ≤ (∫ x, |φ x|) ^ 2 * L⁻¹ ^ (4 : ℕ) := by
  let T := PAMTorus L
  let ν : Measure T := volume
  let a := L⁻¹ ^ (4 : ℕ)
  let F (x : T) (ω : Ω) := w x * ξ x ω
  have ha : 0 ≤ a := by unfold a; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφS 0)
  have hF : Measurable (uncurry F) := (hw.comp measurable_fst).mul hξ
  have hFB (z : T) (ω : Ω) : |F z ω| ≤ a * B ω := by
    rw [show F z ω = w z * ξ z ω from rfl,abs_mul]
    exact mul_le_mul (hwB z) (hξB z ω) (abs_nonneg _) ha
  have hE := expectation_integral_product
    (μ := ν) F F hF hF (fun ω ↦ a * B ω) (fun ω ↦ a * B ω)
    (hB.const_mul a) (hB.const_mul a) hFB hFB
  let D (p : (T × T) × T) := (w p.1.1 * φ (p.1.1-p.2)) * (w p.1.2 * φ (p.1.2-p.2))
  have hDm : Measurable D :=
    ((hw.comp measurable_fst.fst).mul (hφ.comp (measurable_fst.fst.sub measurable_snd))).mul
      ((hw.comp measurable_fst.snd).mul (hφ.comp (measurable_fst.snd.sub measurable_snd)))
  have hDI : Integrable D ((ν.prod ν).prod ν) := by
    refine (integrable_const ((a*M)^2)).mono' hDm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    simp only [D,Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (mul_le_mul (hwB _) (hφS _) (abs_nonneg _) ha)
      (mul_le_mul (hwB _) (hφS _) (abs_nonneg _) ha) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg ha hM)
  have hCov (p : T × T) : (∫ ω, F p.1 ω * F p.2 ω ∂P) = ∫ y, D (p,y) ∂ν := by
    have hV' : (fun ω ↦ ξ p.1 ω * ξ p.2 ω) =ᵐ[P]
        (fun ω ↦ W.evaluate (mollifierNoiseTest hφ hφS p.1) ω *
          W.evaluate (mollifierNoiseTest hφ hφS p.2) ω) := (hV p.1).mul (hV p.2)
    calc
      _ = (w p.1 * w p.2) * (∫ ω, ξ p.1 ω * ξ p.2 ω ∂P) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun ω ↦ by unfold F; ring
      _ = (w p.1 * w p.2) * (∫ y, φ (p.1-y) * φ (p.2-y) ∂ν) := by
        rw [integral_congr_ae hV',W.integral_noise_product,mollifierNoiseTest_inner]
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun y ↦ by unfold D; ring
  let b := ∫ x, |φ x| ∂ν
  have hq (y : T) : |∫ x, w x * φ (x-y) ∂ν| ≤ a * b := by
    have hφym : Measurable (fun x : T ↦ φ (x-y)) :=
      hφ.comp (measurable_id.sub measurable_const)
    have hφy : Integrable (fun x : T ↦ |φ (x-y)|) ν := by
      apply (integrable_const M).mono'
        ((continuous_abs.measurable.comp hφym).aestronglyMeasurable)
      exact .of_forall fun x ↦ by
        simpa only [Function.comp_apply,Real.norm_eq_abs,abs_abs] using hφS (x-y)
    calc
      _ ≤ ∫ x : T, ‖w x * φ (x-y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x : T, a * |φ (x-y)| ∂ν := by
        apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hφy.const_mul a)
        exact .of_forall fun x ↦ by
          change ‖w x * φ (x-y)‖ ≤ a * |φ (x-y)|
          rw [Real.norm_eq_abs,abs_mul]
          exact mul_le_mul_of_nonneg_right (hwB x) (abs_nonneg _)
      _ = a * b := by
        rw [integral_const_mul]
        exact congrArg (a * ·) (integral_sub_right_eq_self (μ := ν) (fun x : T ↦ |φ x|) y)
  rw [show (∫ ω, (∫ x, w x * ξ x ω) ^ 2 ∂P) =
    ∫ ω, (∫ x, F x ω ∂ν) * (∫ x, F x ω ∂ν) ∂P from by
      simp only [pow_two]
      rfl,hE]
  simp_rw [hCov]
  rw [integral_integral_swap hDI]
  have hProd (y : T) : (∫ p, D (p,y) ∂(ν.prod ν)) = (∫ x, w x * φ (x-y) ∂ν) ^ 2 := by
    rw [pow_two]
    exact integral_prod_mul (μ := ν) (ν := ν) (fun x : T ↦ w x * φ (x-y)) (fun x : T ↦ w x * φ (x-y))
  simp_rw [hProd]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const ((a*b)^2))
    (.of_forall fun y ↦ ?_)).trans_eq ?_
  · rw [← sq_abs (∫ x, w x * φ (x-y) ∂ν)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq y) _
  · rw [integral_const, Measure.real_def, show ν univ = ENNReal.ofReal (L^4) from torusVolume4 L,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    unfold a b
    have hL : 0 < L := Fact.out
    field_simp [hL.ne']
    ring

end PAM4D
