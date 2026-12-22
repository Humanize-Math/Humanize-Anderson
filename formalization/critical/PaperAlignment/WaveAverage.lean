import PaperAlignment.WaveAverageCompare

/-! The finite-wave variance and approximation estimates with explicit constants. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

variable [IsProbabilityMeasure μ]

structure WaveMoments (μ : Measure Ω) (Z : WaveIndex n → Ω → ℝ)
    (b A E D : ℝ) : Prop where
  fourth : ∀ k, MemLp (Z k) 4 μ
  centered : ∀ k, (∫ ω, Z k ω ∂μ) = 0
  orthogonal : ∀ k l, k ≠ l → (∫ ω, Z k ω * Z l ω ∂μ) = 0
  second : ∀ k, (∫ ω, Z k ω ^ 2 ∂μ) ≤ A
  cumulant : ∀ k l, fourthPair μ (Z k) (Z l) ≤ E
  bias : ∀ k, |(∫ ω, Z k ω ^ 2 ∂μ) - b| ≤ D

theorem WaveMoments.mean_error (h : WaveMoments μ Z b A E D) (hn : 0 < n)
    (hS : ∀ k, Integrable (S k) μ)
    (hF : ∀ k, (∫ ω, |S k ω - Z k ω| ∂μ) ≤ F)
    (hl : 1/(n:ℝ)^2 ≤ b) (hu : b ≤ 1) :
    (∫ ω, |estimate (fun k => S k ω) - b| ∂μ) ≤
      2 * (n:ℝ)^2 * F + (Real.sqrt (2*A^2 / (n:ℝ)^4 + E) + D) := by
  have hv := squareMean_variance_le hn h.fourth h.centered h.orthogonal h.second h.cumulant
  have hb := squareMean_bias hn h.fourth h.bias
  exact (estimate_error hn h.fourth hS hF hl hu).trans
    (add_le_add le_rfl ((abs_cost (squareMean_L2 h.fourth) hb).trans
      (add_le_add (Real.sqrt_le_sqrt hv) le_rfl)))

def ScaledMoments (μ : Measure Ω) (Z : WaveIndex n → Ω → ℝ)
    (b A E D : ℝ) := WaveMoments μ Z b (A/(n:ℝ)) (E/(n:ℝ)^6) (D/(n:ℝ)^3)

theorem ScaledMoments.avgwaves (h : ScaledMoments μ Z b A E D) (hn : 0 < n) :
    variance (fun ω => squareMean (fun k => Z k ω)) μ ≤ (2*A^2+E) / (n:ℝ)^6 := by
  unfold ScaledMoments at h
  refine (squareMean_variance_le hn h.fourth h.centered h.orthogonal
    h.second h.cumulant).trans_eq ?_
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem ScaledMoments.varianceone (h : ScaledMoments μ Z b A E D) (hn : 0 < n)
    (hS : ∀ k, Integrable (S k) μ)
    (hF : ∀ k, (∫ ω, |S k ω - Z k ω| ∂μ) ≤ F/(n:ℝ)^5)
    (hl : 1/(n:ℝ)^2 ≤ b) (hu : b ≤ 1) :
    (∫ ω, |estimate (fun k => S k ω) - b| ∂μ) ≤
      (2*F + D + Real.sqrt (2*A^2+E))/(n:ℝ)^3 := by
  have hv := h.avgwaves hn
  unfold ScaledMoments at h
  have hb := squareMean_bias hn h.fourth h.bias
  refine (estimate_error hn h.fourth hS hF hl hu).trans
    ((add_le_add le_rfl ((abs_cost (squareMean_L2 h.fourth) hb).trans
      (add_le_add (Real.sqrt_le_sqrt hv) le_rfl))).trans_eq ?_)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div' _ (by positivity),show (n:ℝ)^6 = ((n:ℝ)^3)^2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

end Critical.Waves
end
