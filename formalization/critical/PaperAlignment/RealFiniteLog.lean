import PaperAlignment.RealFiniteMoment

/-! The logarithmic approximation has error controlled by the first
moment of the exponential distribution divided by the cutoff index. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Layer
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 420000
variable {n : ℕ} {u : ℝ}

theorem scaled_bounds (hn : 0 < n) (_hu : 0 < u) :
    u * shrink n u ≤ (n:ℝ) * (1-shrink n u) ∧ (n:ℝ) * (1-shrink n u) ≤ u := by
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  let v := u/(n:ℝ)
  have he : (n:ℝ) * v = u := mul_div_cancel₀ _ hh.ne'
  have hl := Real.add_one_le_exp v
  have hf : v*Real.exp (-v) ≤ 1 - Real.exp (-v) := by
    have h := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-v)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    linarith
  have hg : 1 - Real.exp (-v) ≤ v := by linarith only [Real.add_one_le_exp (-v)]
  constructor
  · have hs := mul_le_mul_of_nonneg_left hf hh.le
    rw [← mul_assoc,he] at hs
    exact hs
  · exact (mul_le_mul_of_nonneg_left hg hh.le).trans_eq he

theorem log_cost (hn : 0 < n) (hu : 0 < u) :
    0 ≤ Real.log u - (Real.log (n:ℝ) + Real.log (1-shrink n u)) ∧
    Real.log u - (Real.log (n:ℝ) + Real.log (1-shrink n u)) ≤ u/(n:ℝ) := by
  have hh : (0:ℝ) < n := by exact_mod_cast hn
  have he := sub_pos.mpr (shrink_lt hn hu)
  obtain ⟨hl,hr⟩ := scaled_bounds hn hu
  rw [← Real.log_mul hh.ne' he.ne']
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) hr),?_⟩
  have h := Real.log_le_log (mul_pos hu (show 0 < shrink n u from Real.exp_pos _)) hl
  rw [Real.log_mul hu.ne' (show 0 < shrink n u from Real.exp_pos _).ne',shrink,Real.log_exp] at h
  unfold shrink
  linarith only [h]

theorem mean_integrable : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
  simpa only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] using
    Real.GammaIntegral_convergent (show (0:ℝ)<2 by norm_num)

end Critical.TwoLoop.Return.FinitePart.Layer
end
