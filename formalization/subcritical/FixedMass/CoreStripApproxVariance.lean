import FixedMass.CoreStripCellAssembly

/-! Transferring a strip variance through the almost-sure regional
localization error. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_sq_centeredApprox_le {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {d : ℝ} (hd : 0 ≤ d) (hDiff : ∀ᵐ p ∂μ, |F p-G p| ≤ d) :
    (∫ p, (centeredKernelStatistic μ G p)^2 ∂μ) ≤ 2*variance F μ + 8*d^2 := by
  let X := centeredKernelStatistic μ F
  let Y := centeredKernelStatistic μ G
  have hX : MemLp X 2 μ := hF.sub (memLp_const _)
  have hY : MemLp Y 2 μ := hG.sub (memLp_const _)
  have hMean : |(∫ p, F p ∂μ) - ∫ p, G p ∂μ| ≤ d := by
    rw [← integral_sub (hF.integrable one_le_two) (hG.integrable one_le_two)]
    simpa only [Real.norm_eq_abs, measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun p ↦ F p - G p)
        (hDiff.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  have hDiff' : ∀ᵐ p ∂μ, |X p-Y p| ≤ 2*d := by
    filter_upwards [hDiff] with p hp
    have hEq : X p-Y p = (F p-G p) - ((∫ p, F p ∂μ) - ∫ p, G p ∂μ) := by
      dsimp only [X,Y,centeredKernelStatistic]
      ring
    rw [hEq]
    exact (abs_sub _ _).trans ((add_le_add hp hMean).trans_eq (by ring))
  have hBound : ∀ᵐ p ∂μ, (Y p)^2 ≤ 2*(X p)^2 + 8*d^2 := by
    filter_upwards [hDiff'] with p hp
    have hSq : (X p-Y p)^2 ≤ (2*d)^2 := by
      rw [← sq_abs (X p-Y p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp _
    nlinarith only [sq_nonneg (2*X p-Y p),hSq]
  have hI : Integrable (fun p ↦ 2*(X p)^2 + 8*d^2) μ := (hX.integrable_sq.const_mul 2).add (integrable_const _)
  refine (integral_mono_ae hY.integrable_sq hI hBound).trans_eq ?_
  rw [integral_add (hX.integrable_sq.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul,variance_eq_integral hF.aestronglyMeasurable.aemeasurable]
  rfl

theorem sum_integral_sq_centeredApprox_le {I : Type*} [Fintype I] (F G : I → Ω → ℝ)
    (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 μ) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hDiff : ∀ i, ∀ᵐ p ∂μ, |F i p - G i p| ≤ d i) :
    (∑ i, ∫ p, (centeredKernelStatistic μ (G i) p)^2 ∂μ) ≤
      2 * (∑ i, variance (F i) μ) + 8*(∑ i, d i)^2 := by
  calc
    _ ≤ ∑ i, (2*variance (F i) μ + 8*d i^2) := Finset.sum_le_sum fun i _ ↦
      integral_sq_centeredApprox_le (hF i) (hG i) (hd i) (hDiff i)
    _ = 2 * (∑ i, variance (F i) μ) + 8*(∑ i, d i^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by
      refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
      rw [pow_two,Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hd j) hi) (hd i)

end FixedMass
