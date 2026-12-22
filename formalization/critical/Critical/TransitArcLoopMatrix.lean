import Critical.TransitArcLoopBudget

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin PAM4D FixedMass MeasureTheory Modes
open Shield.Alarm.Mass (radiusTime pos)
set_option maxHeartbeats 450000
local notation "I" => PAM4D.Grid 4
variable {N σ s r t H : ℝ}


theorem metric_budget (hh : 4000000000 ≤ H) (hσ : 0 ≤ σ) (hs : 0 ≤ s)
    (ht : s ≤ 1/H^100) :
    (4*(1200*s)*(σ/H^30 + s*(H^14*σ)) + 2*(2*s)*(σ/H^25))*(1/H^99) ≤
      s*σ/H^104/16 := by
  have hu : 1 ≤ H := by linarith only [hh]
  have hp := zero_lt_one.trans_le hu
  have ha : s*(H^14*σ) ≤ σ/H^25 := by
    refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
    have he : 1/H^100*(H^14*σ) = σ/H^86 := by field_simp;ring
    rw [he]
    exact div_le_div_of_nonneg_left hσ (by positivity) (pow_le_pow_right₀ hu (by decide))
  have hb : σ/H^30 ≤ σ/H^25 :=
    div_le_div_of_nonneg_left hσ (by positivity) (pow_le_pow_right₀ hu (by decide))
  refine le_trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hb ha) (by positivity)) le_rfl)
    (by positivity)) ?_
  have he : (4*(1200*s)*(σ/H^25 + σ/H^25) + 2*(2*s)*(σ/H^25))*(1/H^99) =
      9604*(s*σ/H^124) := by field_simp;ring
  rw [he,show (124:ℕ) = 104+20 by decide,pow_add,← div_div]
  have hc : 16*9604 ≤ H^20 :=
    le_trans (by linarith only [hh] : 16*9604 ≤ H) (le_self_pow₀ hu (by decide))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ s*σ/H^104 by positivity)]

end Critical.Tangent.Cubic.Feed
