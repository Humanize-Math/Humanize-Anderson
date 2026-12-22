import Critical.RadialComparePartial

/-! At the same length the old and new variances are closer than
needed for a full dyadic step. This keeps the original observation
within twice the bound along a level curve. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Filter
set_option maxHeartbeats 320000

variable {R N c d u v μ ν a b : ℝ}

theorem close_variance (hu : 0 < u) (hv : 0 < v)
    (h₁ : |2*Real.pi^2/u - N| ≤ N/8) (h₂ : |2*Real.pi^2/v - N| ≤ N/8) :
    u ≤ 3/2*v := by
  have he : 2*Real.pi^2/v ≤ (3/2)*(2*Real.pi^2/u) := by
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_nonneg _).trans h₁]
  have hf : 2*Real.pi^2*u ≤ (3/2*v)*(2*Real.pi^2) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hv hu] at he
    linarith only [he]
  exact le_of_mul_le_mul_left (by rwa [mul_comm (3/2*v)] at hf)
    (show (0:ℝ) < 2*Real.pi^2 by positivity)

theorem close_mean (hu : 0 < u) (hv : 0 < v) (hR : 0 < R)
    (h₁ : |2*Real.pi^2/u - N| ≤ N/8) (h₂ : |2*Real.pi^2/v - N| ≤ N/8)
    (h₀ : |a/u| ≤ R) (ha : |a-d^2*μ| ≤ R/60*u)
    (hb : |b-d^2*ν| ≤ R/60*v) (hm : d^2*|ν-μ| ≤ R/4*v) : |b/v| ≤ 2*R := by
  have hh := close_variance hu hv h₁ h₂
  rw [abs_div,abs_of_pos hu,div_le_iff₀ hu] at h₀
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
  have hw : |d^2*ν-d^2*μ| ≤ R/4*v := by
    rwa [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [abs_sub_comm] at ha
  have hs := (abs_sub_le b (d^2*ν) a).trans
    (add_le_add hb ((abs_sub_le _ (d^2*μ) _).trans (add_le_add hw ha)))
  linarith only [hs,h₀,abs_sub_abs_le_abs_sub b a,mul_le_mul_of_nonneg_left hh hR.le,mul_pos hR hv]

end Critical.Shield.Method.Vary.Gauge
