import PaperAlignment.WaveAverageMoments

/-! The double sum of cumulants has no off-diagonal covariance pairing. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

variable [IsProbabilityMeasure μ]

theorem squareMean_variance (h : ∀ k, MemLp (Z k) 4 μ)
    (hz : ∀ k, (∫ ω, Z k ω ∂μ) = 0) :
    variance (fun ω => squareMean (fun k => Z k ω)) μ =
      (∑ k, ∑ l, (2 * (∫ ω, Z k ω * Z l ω ∂μ) ^ 2 + fourthPair μ (Z k) (Z l))) /
        ((n:ℝ)^4)^2 := by
  rw [variance_def' (squareMean_L2 h)]
  change (∫ ω, squareMean (fun k => Z k ω)^2 ∂μ) -
      (∫ ω, squareMean (fun k => Z k ω) ∂μ)^2 = _
  rw [squareMean_square h,squareMean_expect h,div_pow,← sub_div,sq (∑ _, _)]
  simp_rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
   
    fourthPair_centered (hz _) (hz _)]

theorem squareMean_variance_le (hn : 0 < n) (h : ∀ k, MemLp (Z k) 4 μ)
    (hz : ∀ k, (∫ ω, Z k ω ∂μ) = 0)
    (ho : ∀ k l, k ≠ l → (∫ ω, Z k ω * Z l ω ∂μ) = 0)
    (hs : ∀ k, (∫ ω, Z k ω ^ 2 ∂μ) ≤ A)
    (hc : ∀ k l, fourthPair μ (Z k) (Z l) ≤ E) :
    variance (fun ω => squareMean (fun k => Z k ω)) μ ≤ 2*A^2 / (n:ℝ)^4 + E := by
  classical
  have hh (k l) : 2 * (∫ ω, Z k ω * Z l ω ∂μ) ^ 2 + fourthPair μ (Z k) (Z l) ≤
      (if k=l then 2*A^2 else 0) + E := by
    refine add_le_add ?_ (hc k l)
    by_cases he : k = l
    · subst l
      simp only [if_true,← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg (fun _ => sq_nonneg _)) (hs k) 2) (by norm_num)
    · rw [if_neg he,ho k l he]
      norm_num
  rw [squareMean_variance h hz]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun l _ => hh k l) (sq_nonneg _)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,wave_card,nsmul_eq_mul,Nat.cast_pow]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

end Critical.Waves
end
