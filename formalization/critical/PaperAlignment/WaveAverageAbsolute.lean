import PaperAlignment.WaveAverageVariance

/-! Mean bias and the fluctuation around the true expectation. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

variable [IsProbabilityMeasure μ]

theorem squareMean_bias (hn : 0 < n) (h : ∀ k, MemLp (Z k) 4 μ)
    (hb : ∀ k, |(∫ ω, Z k ω ^ 2 ∂μ) - b| ≤ D) :
    |(∫ ω, squareMean (fun k => Z k ω) ∂μ) - b| ≤ D := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he (c : ℝ) : ∑ _k : WaveIndex n, c = (n:ℝ)^4*c := by
    rw [Finset.sum_const,Finset.card_univ,wave_card,nsmul_eq_mul,Nat.cast_pow]
  rw [squareMean_expect h,div_sub' (by positivity),abs_div,
    abs_of_pos (by positivity : 0 < (n:ℝ)^4),div_le_iff₀ (by positivity)]
  rw [← he b,← Finset.sum_sub_distrib,mul_comm D,← he D]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => hb k))

theorem abs_mean_le {Y : Ω → ℝ} (h : MemLp Y 2 μ) :
    (∫ ω, |Y ω - ∫ w, Y w ∂μ| ∂μ) ≤ Real.sqrt (variance Y μ) := by
  let f := fun ω => |Y ω - ∫ w, Y w ∂μ|
  have hf : MemLp f 2 μ := (h.sub (memLp_const _)).abs
  have hh := variance_nonneg f μ
  rw [variance_def' hf] at hh
  apply Real.le_sqrt_of_sq_le
  rw [variance_eq_integral h.aestronglyMeasurable.aemeasurable]
  simpa only [f,Pi.pow_apply,sq_abs] using sub_nonneg.mp hh

theorem abs_cost {Y : Ω → ℝ} (h : MemLp Y 2 μ)
    (hb : |(∫ ω, Y ω ∂μ) - b| ≤ D) :
    (∫ ω, |Y ω - b| ∂μ) ≤ Real.sqrt (variance Y μ) + D := by
  have hi := h.integrable one_le_two
  refine (integral_mono ((hi.sub (integrable_const b)).abs)
    (((hi.sub (integrable_const (∫ w, Y w ∂μ))).abs).add (integrable_const D))
    (fun ω => (abs_sub_le (Y ω) (∫ w, Y w ∂μ) b).trans (add_le_add le_rfl hb))).trans ?_
  erw [integral_add ((hi.sub (integrable_const _)).abs) (integrable_const _)]
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add (abs_mean_le h) le_rfl

end Critical.Waves
end
