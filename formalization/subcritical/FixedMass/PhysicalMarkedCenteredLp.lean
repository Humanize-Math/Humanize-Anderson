import FixedMass.PhysicalMarkedPointFlow
import FixedMass.CoreStripCellAssembly
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Centering preserves a pointwise finite-p bound up to the factor two. -/

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace FixedMass

theorem eLpNorm_centeredKernelStatistic_le_of_integral_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : 0 ≤ B)
    (hI : Integrable (fun ω => |X ω|) μ) (hMean : (∫ ω,|X ω| ∂μ) ≤ B)
    {p : ℕ} (hp : 0 < p) (hIp : Integrable (fun ω => |X ω|^p) μ)
    (hMoment : (∫ ω,|X ω|^p ∂μ) ≤ B^p) :
    eLpNorm (centeredKernelStatistic μ X) p μ ≤ ENNReal.ofReal (2*B) := by
  let c := ∫ ω,X ω ∂μ
  have hc : ‖c‖ ≤ B := (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using hMean)
  have hAbs : eLpNorm (fun ω => |X ω|) p μ = eLpNorm X p μ := by
    simpa only [Real.norm_eq_abs] using (eLpNorm_norm (p := (p:ℝ≥0∞)) (μ := μ) X)
  have hX' : eLpNorm X p μ ≤ ENNReal.ofReal B := hAbs.ge.trans
    ((eLpNorm_nonneg_nat_le_iff μ (fun ω => abs_nonneg (X ω)) hB hp hIp).2 hMoment)
  have hNc : eLpNorm (fun _ : Ω => -c) p μ ≤ ENNReal.ofReal B := by
    have h := eLpNorm_le_of_ae_bound (p := (p:ℝ≥0∞)) (μ := μ)
      (ae_of_all _ (fun _ : Ω => (show ‖-c‖ ≤ B by simpa only [norm_neg] using hc)))
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using h
  have hp₁ : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have hEq : centeredKernelStatistic μ X = X+(fun _ : Ω => -c) := by
    funext ω
    simp only [centeredKernelStatistic,Pi.add_apply,sub_eq_add_neg,c]
  rw [hEq]
  exact ((eLpNorm_add_le hX.aestronglyMeasurable aestronglyMeasurable_const hp₁).trans
    (add_le_add hX' hNc)).trans_eq (by rw [← ENNReal.ofReal_add hB hB,two_mul])

end FixedMass
