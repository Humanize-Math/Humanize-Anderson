import FixedMass.LocalBernstein
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Factorial moments for the excess in §5.2 imply a Gaussian bound at
tilts below the inverse excess scale. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centered_factorial_moment_local_mgf {X : Ω → ℝ} (hX : Measurable X)
    (hPow : ∀ n : ℕ, Integrable (fun sample ↦ |X sample| ^ n) μ)
    (hMean : (∫ sample, X sample ∂μ) = 0) {C t : ℝ} (hC : 0 ≤ C)
    (hMom : ∀ n : ℕ, 2 ≤ n → (∫ sample, |X sample| ^ n ∂μ) ≤ n.factorial * C ^ n)
    (ht : |t| * C ≤ 1 / 2) :
    Integrable (fun sample ↦ Real.exp (t * X sample)) μ ∧
      mgf X μ t ≤ Real.exp (2 * C ^ 2 * t ^ 2) := by
  let d := |t| * C
  let F (n : ℕ) (sample : Ω) := (t * X sample) ^ n / (n.factorial : ℝ)
  have hd0 : 0 ≤ d := mul_nonneg (abs_nonneg _) hC
  have hd : d < 1 := ht.trans_lt (by norm_num)
  have hGeo := summable_geometric_of_norm_lt_one (show ‖d‖ < 1 by rw [Real.norm_of_nonneg hd0]; exact hd)
  have hFNorm (n : ℕ) (sample : Ω) :
      ‖F n sample‖ = (|t| ^ n / (n.factorial : ℝ)) * |X sample| ^ n := by
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, mul_pow, Nat.abs_cast, mul_div_right_comm]
  have hFI (n : ℕ) : Integrable (F n) μ := by
    refine (integrable_norm_iff (((hX.const_mul t).pow_const n).div_const _).aestronglyMeasurable).1 ?_
    change Integrable (fun sample ↦ ‖F n sample‖) μ
    simp_rw [hFNorm]
    exact (hPow n).const_mul _
  have hBound (n : ℕ) (hn : 2 ≤ n) : (∫ sample, ‖F n sample‖ ∂μ) ≤ d ^ n := by
    simp_rw [hFNorm, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hMom n hn) (by positivity)).trans_eq ?_
    have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
    dsimp only [d]
    rw [mul_pow]
    field_simp
    ring
  have hTail : Summable (fun n : ℕ ↦ ∫ sample, ‖F (n + 2) sample‖ ∂μ) :=
    (hGeo.comp_injective (fun m n h ↦ Nat.add_right_cancel h)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) (fun n ↦ hBound (n + 2) (by omega))
  have hSum : Summable (fun n : ℕ ↦ ∫ sample, ‖F n sample‖ ∂μ) := (summable_nat_add_iff 2).1 hTail
  have hExpSeries (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) :=
    ((NormedSpace.expSeries_div_hasSum_exp ℝ x).tsum_eq.trans (congrFun Real.exp_eq_exp_ℝ x).symm).symm
  have hEZ (sample : Ω) : ‖Real.exp (t * X sample)‖ₑ ≤ ∑' n : ℕ, ‖F n sample‖ₑ := by
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    have hSumAbs : Summable (fun n ↦ ‖F n sample‖) := by
      simpa only [F, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
        NormedSpace.expSeries_div_summable ℝ |t * X sample|
    calc
      _ ≤ ENNReal.ofReal (Real.exp |t * X sample|) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_abs_self _))
      _ = _ := by
        rw [hExpSeries, show (fun n : ℕ ↦ |t * X sample| ^ n / (n.factorial : ℝ)) = fun n ↦ ‖F n sample‖ by
          funext n
          simp only [F, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]]
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hSumAbs]
        simp only [ofReal_norm_eq_enorm]
  have hExpInt : Integrable (fun sample ↦ Real.exp (t * X sample)) μ := by
    refine ⟨(hX.const_mul t).exp.aestronglyMeasurable, ?_⟩
    apply (lintegral_mono hEZ).trans_lt
    rw [lintegral_tsum (fun n ↦ (hFI n).aestronglyMeasurable.enorm)]
    have hF (n : ℕ) : (∫⁻ sample, ‖F n sample‖ₑ ∂μ) =
        ENNReal.ofReal (∫ sample, ‖F n sample‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_enorm (hFI n)).symm
    simp_rw [hF]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hSum]
    exact ENNReal.ofReal_lt_top
  have hMain := (hasSum_integral_of_summable_integral_norm hFI hSum).summable
  have hStart : (∫ sample, F 0 sample ∂μ) = 1 := by simp [F]
  have hFirst : (∫ sample, F 1 sample ∂μ) = 0 := by simp [F, integral_const_mul, hMean]
  have hTailLe : (∑' n, ∫ sample, F (n + 2) sample ∂μ) ≤ 2 * d ^ 2 := by
    have hGeo' : Summable (fun n : ℕ ↦ d ^ (n + 2)) := (summable_nat_add_iff 2).2 hGeo
    calc
      _ ≤ ∑' n : ℕ, d ^ (n + 2) := (summable_nat_add_iff 2).2 hMain |>.tsum_le_tsum
        (fun n ↦ (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hBound (n + 2) (by omega)))) hGeo'
      _ = (1 - d)⁻¹ * d ^ 2 := by
        simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_norm_lt_one (show ‖d‖ < 1 by rwa [Real.norm_of_nonneg hd0])]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by rw [← one_div, div_le_iff₀ (sub_pos.mpr hd)]; exact (by linarith only [show d ≤ 1 / 2 from ht]))
        (sq_nonneg _)
  refine ⟨hExpInt, ?_⟩
  rw [mgf]
  have hExpEq (sample : Ω) : Real.exp (t * X sample) = ∑' n, F n sample := hExpSeries _
  simp_rw [hExpEq]
  rw [← integral_tsum_of_summable_integral_norm hFI hSum, ← hMain.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hStart, hFirst, add_zero]
  refine (add_le_add_left hTailLe 1).trans ?_
  rw [show 2 * d ^ 2 = 2 * C ^ 2 * t ^ 2 by simp only [d, mul_pow, sq_abs]; ring, add_comm]
  exact Real.add_one_le_exp _

end FixedMass
