import PaperAlignment.WaveAverageAbsolute

/-! No second moments of the reconstructed waves are needed. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

variable [IsProbabilityMeasure μ]

theorem estimate_integrable (hn : 0 < n) (hS : ∀ k, Integrable (S k) μ) :
    Integrable (fun ω => estimate (fun k => S k ω)) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact estimate_continuous.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr (fun k => (hS k).aemeasurable)).aestronglyMeasurable
  filter_upwards with ω
  obtain ⟨hl,hu⟩ := estimate_range hn (fun k => S k ω)
  rw [Real.norm_of_nonneg ((by positivity : 0 ≤ 1/(n:ℝ)^2).trans hl)]
  exact hu

theorem estimate_compare (hn : 0 < n) (hS : ∀ k, Integrable (S k) μ)
    (hZ : ∀ k, Integrable (Z k) μ)
    (hF : ∀ k, (∫ ω, |S k ω - Z k ω| ∂μ) ≤ F) :
    (∫ ω, |estimate (fun k => S k ω) - estimate (fun k => Z k ω)| ∂μ) ≤
      2 * (n:ℝ)^2 * F := by
  have hi (k) : Integrable (fun ω => |S k ω - Z k ω|) μ :=
    ((hS k).sub (hZ k)).abs
  have hh := integrable_finset_sum Finset.univ (fun k _ => hi k)
  refine (integral_mono ((estimate_integrable hn hS).sub (estimate_integrable hn hZ)).abs
    ((hh.div_const ((n:ℝ)^2)).const_mul 2)
    (fun ω => estimate_sum (fun k => S k ω) (fun k => Z k ω))).trans ?_
  rw [integral_const_mul,integral_div,integral_finset_sum _ (fun k _ => hi k)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s:=Finset.univ) fun k _ => hF k) (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,wave_card,nsmul_eq_mul,Nat.cast_pow]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem estimate_error (hn : 0 < n) (h : ∀ k, MemLp (Z k) 4 μ)
    (hS : ∀ k, Integrable (S k) μ)
    (hF : ∀ k, (∫ ω, |S k ω - Z k ω| ∂μ) ≤ F)
    (hl : 1/(n:ℝ)^2 ≤ b) (hu : b ≤ 1) :
    (∫ ω, |estimate (fun k => S k ω) - b| ∂μ) ≤
      2 * (n:ℝ)^2 * F + (∫ ω, |squareMean (fun k => Z k ω) - b| ∂μ) := by
  have hZ (k) := (h k).integrable (by norm_num)
  have he := estimate_integrable hn hS
  have hf := estimate_integrable hn hZ
  have ha := (he.sub hf).abs
  have hc := (((squareMean_L2 h).integrable one_le_two).sub (integrable_const b)).abs
  refine (integral_mono (he.sub (integrable_const b)).abs (ha.add hc) ?_).trans ?_
  · intro ω
    exact (abs_sub_le (estimate (fun k => S k ω)) (estimate (fun k => Z k ω)) b).trans
      (add_le_add le_rfl (estimate_better hl hu _))
  erw [integral_add ha hc]
  exact add_le_add (estimate_compare hn hS hZ hF) le_rfl

end Critical.Waves
end
