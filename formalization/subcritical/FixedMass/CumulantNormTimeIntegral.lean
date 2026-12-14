import FixedMass.CumulantWeightedTransport
import Mathlib.MeasureTheory.Integral.Prod

/-! A relative cumulant norm after adding a time integral on a finite
clock interval. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem integrable_scaledCumulantNorm_param {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} {R : ℝ} (hR : 0 < R) (p : ℤ)
    (Y : Ω → (Fin n → PAMTorus 1) → ℂ) (hY : Integrable (uncurry Y) (μ.prod volume)) :
    Integrable (fun s ↦ scaledCumulantNorm p R (Y s)) μ := by
  let Z := Fin n → PAMTorus 1
  let w := uvScaledExteriorWeight (n := n) (L := 1) R 8
  have hw : Continuous w := uvScaledExteriorWeight_continuous R 8 1
  obtain ⟨A,hA⟩ := (isCompact_range hw).bddAbove
  have hI : Integrable (fun z : Ω × Z ↦ w z.2 * ‖Y z.1 z.2‖) (μ.prod volume) := by
    refine (hY.norm.const_mul A).mono'
      ((hw.measurable.comp measurable_snd).aestronglyMeasurable.mul hY.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    have hw₀ : 0 ≤ w z.2 := zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 z.2)
    rw [Real.norm_of_nonneg (mul_nonneg hw₀ (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z.2)) (norm_nonneg _)
  exact hI.integral_prod_left.const_mul _

set_option maxHeartbeats 850000 in
theorem scaledCumulantNorm_add_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] {n : ℕ} {R : ℝ} (hR : 0 < R) (p : ℤ)
    (F G : (Fin n → PAMTorus 1) → ℂ) (Y : Ω → (Fin n → PAMTorus 1) → ℂ)
    (hF : Integrable F) (hY : Integrable (uncurry Y) (μ.prod volume))
    (hEq : ∀ x, G x = F x + ∫ s, Y s x ∂μ) :
    scaledCumulantNorm p R G ≤ scaledCumulantNorm p R F +
      ∫ s, scaledCumulantNorm p R (Y s) ∂μ := by
  let Z := Fin n → PAMTorus 1
  let w := uvScaledExteriorWeight (n := n) (L := 1) R 8
  have hw : Continuous w := uvScaledExteriorWeight_continuous R 8 1
  have hw₀ (z : Z) : 0 ≤ w z := zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 z)
  obtain ⟨A,hA⟩ := (isCompact_range hw).bddAbove
  have hW (K : Z → ℂ) (hK : Integrable K) : Integrable (fun x ↦ w x * ‖K x‖) := by
    refine (hK.norm.const_mul A).mono' (hw.measurable.aestronglyMeasurable.mul hK.norm.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _)
  let Yw (s : Ω) (x : Z) := w x * ‖Y s x‖
  have hYw : Integrable (uncurry Yw) (μ.prod volume) := by
    refine (hY.norm.const_mul A).mono'
      ((hw.measurable.comp measurable_snd).aestronglyMeasurable.mul hY.norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    change ‖w z.2 * ‖Y z.1 z.2‖‖ ≤ A*‖Y z.1 z.2‖
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ z.2) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hA (mem_range_self z.2)) (norm_nonneg _)
  have hG : Integrable G := by
    have h := hF.add hY.integral_prod_right
    exact h.congr (.of_forall fun x ↦ (hEq x).symm)
  have hYwI : Integrable (fun x ↦ ∫ s, Yw s x ∂μ) := hYw.integral_prod_right
  have hBound : (∫ x, w x * ‖G x‖) ≤
      (∫ x,w x * ‖F x‖) + ∫ x, ∫ s,Yw s x ∂μ := by
    rw [← integral_add (hW F hF) hYwI]
    refine integral_mono (hW G hG) ((hW F hF).add hYwI) fun x ↦ ?_
    have hNorm := norm_integral_le_integral_norm (μ := μ) (fun s ↦ Y s x)
    change w x * ‖G x‖ ≤ w x * ‖F x‖ + ∫ s, w x * ‖Y s x‖ ∂μ
    rw [hEq,integral_const_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left hNorm _)) (hw₀ x)
  rw [← integral_integral_swap hYw] at hBound
  change R^p * (∫ x,w x * ‖G x‖) ≤ R^p * (∫ x,w x * ‖F x‖) +
    ∫ s, R^p * (∫ x,Yw s x) ∂μ
  rw [integral_const_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left hBound (zpow_nonneg hR.le _)

end FixedMass

