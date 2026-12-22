import Critical.TransitArcLoopLimits
import Critical.TransitArcLoopScale
import Critical.TransitArcLoopCancel

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin PAM4D FixedMass MeasureTheory Modes
open Shield.Alarm.Mass (radiusTime pos)
set_option maxHeartbeats 450000
local notation "I" => PAM4D.Grid 4
variable {N σ s r t H : ℝ}

theorem packet_lower (hn : 0 < N) (hs : 0 ≤ σ) (r t : ℝ) :
    σ/Origin.root N^104 ≤ pairSize N (packet N σ) r t := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  rw [pairSize,packet]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.exp_pos (r-t)).le) (by positivity))
  rw [show 1/N = 1/Origin.root N^100 by rw [hundred hn]]
  field_simp
  ring

theorem limit_sixteenth (hn : 0 < N) (hs : 0 ≤ σ) {X : ℂ} {l : I}
    (h : damping (radiusTime t) l * ‖X‖ ≤ radiusTime t*σ/Origin.root N^104/16) :
    ‖X‖ ≤ limitAt N (packet N σ) r t l/16 := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  rw [limitAt,div_right_comm,le_div_iff₀ (damping_pos _ _),mul_comm ‖X‖]
  refine h.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [mul_comm,mul_div_right_comm]
  exact mul_le_mul (packet_lower hn hs r t) (warm_small (pos t).le l)
    (pos t).le (by unfold pairSize packet;positivity)

theorem base_budget (hh : 4000000000 ≤ H) (hσ : 0 ≤ σ) (hs : 0 ≤ s)
    (ht : s ≤ 1/H^100) :
    4*(s*(1210*(1/H^75))) * (σ/H^39 + 2*s*(H^14*σ)*(1/H^99)) ≤ s*σ/H^104/16 := by
  have hu : 1 ≤ H := by linarith only [hh]
  have hp := zero_lt_one.trans_le hu
  have ha : 2*s*(H^14*σ)*(1/H^99) ≤ 2*(σ/H^39) := by
    refine le_trans (b:=2*(1/H^100)*(H^14*σ)*(1/H^99)) (by gcongr) ?_
    have he : 2*(1/H^100)*(H^14*σ)*(1/H^99) = 2*(σ/H^185) := by field_simp;ring
    rw [he]
    gcongr <;> first | assumption | norm_num
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) (by positivity)) ?_
  have he : 4*(s*(1210*(1/H^75))) * (σ/H^39 + 2*(σ/H^39)) = 14520*(s*σ/H^114) :=
    by field_simp;ring
  rw [he,show (114:ℕ) = 104+10 by decide,pow_add,← div_div]
  have hc : 16*14520 ≤ H^10 :=
    le_trans (by linarith only [hh] : 16*14520 ≤ H) (le_self_pow₀ hu (by decide))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ s*σ/H^104 by positivity)]

end Critical.Tangent.Cubic.Feed
